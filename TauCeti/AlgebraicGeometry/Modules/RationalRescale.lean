/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis

/-!
# Rescaling a rational trivialization of a line bundle

Every nonzero rational function can be used to change the coordinates of a line bundle.
Represent its inverse by a unit on a nonempty open and multiply the original basis by
that unit on the common domain.
-/

public section

open CategoryTheory Opposite Set TopologicalSpace TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} [IsIntegral X] (M : X.Modules)
  [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X M]
  {U : X.Opens} (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set X))

omit [IsIntegral X] in
/-- A nowhere vanishing section is the generator of a local trivialization. -/
theorem exists_trivializationGenerator_eq_of_nonvanishingLocus_eq (s : Γ(M, U))
    (hs : M.nonvanishingLocus s = U) :
    ∃ t : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U,
      trivializationGenerator M t = s := by
  let f := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul s
    (bijective_smul_of_nonvanishingLocus_eq hs)
  refine ⟨TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ f, ?_⟩
  rw [trivializationGenerator_freePUnitIsoUnit_trans]
  rw [show f.hom.val.app (op (Over.mk (𝟙 U))) (1 : Γ(X, U)) =
      (1 : Γ(X, U)) • M.presheaf.map (𝟙 U).op s from
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app s _ (Over.mk (𝟙 U)) 1]
  simp

/-- A prescribed nonzero rational function occurs as the coordinate of a local basis. -/
theorem exists_trivializationGenerator_rationalFunction_eq (c : X.functionFieldˣ) :
    ∃ (W : X.Opens) (_ : Nonempty W)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W),
      rationalFunction M e hU W (trivializationGenerator M t) = c := by
  obtain ⟨V, _, a, hV, ha, hunit⟩ := exists_isUnit_germ_eq X c c.ne_zero
  let W := V ⊓ U
  have : Nonempty W := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp hV))
  have : Nonempty U := Opens.nonempty_coeSort.mpr hU.nonempty
  let i : W ⟶ U := homOfLE inf_le_right
  let j : W ⟶ V := homOfLE inf_le_left
  let b : Γ(X, W) := X.presheaf.map j.op a
  let s := b • M.presheaf.map i.op (trivializationGenerator M e)
  have hs : M.nonvanishingLocus s = W := by
    rw [nonvanishingLocus_eq_basicOpen e i]
    simp only [s, LinearEquiv.map_smul, trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one]
    exact le_antisymm (X.basicOpen_le _) fun x hx ↦
      (X.mem_basicOpen b x hx).mpr ((hunit.map (X.presheaf.map j.op).hom).map
        (X.presheaf.germ W x hx).hom)
  obtain ⟨t, ht⟩ := exists_trivializationGenerator_eq_of_nonvanishingLocus_eq M s hs
  refine ⟨W, inferInstance, t, ?_⟩
  rw [ht, rationalFunction_smul, rationalFunction_map, rationalFunction_trivializationGenerator,
    mul_one]
  exact (X.presheaf.germ_res_apply j (genericPoint X) (Scheme.genericPoint_mem W) a).trans ha

/-- Rescale all rational coordinates of local sections by one function field unit. -/
theorem exists_rationalFunction_eq_mul_rationalFunction (c : X.functionFieldˣ) :
    ∃ (W : X.Opens)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W)
      (hW : Dense (W : Set X)), ∀ (V : X.Opens) [Nonempty V] (s : Γ(M, V)),
        rationalFunction M t hW V s = c * rationalFunction M e hU V s := by
  obtain ⟨W, h, t, ht⟩ := M.exists_trivializationGenerator_rationalFunction_eq e hU c⁻¹
  have hW := W.isOpen.dense (Opens.nonempty_coeSort.mp h)
  refine ⟨W, t, hW, fun V hV s ↦ ?_⟩
  have : Nonempty (V ⊓ W : X.Opens) := Opens.nonempty_coeSort.mpr
    (hW.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp hV))
  let i : V ⊓ W ⟶ V := homOfLE inf_le_left
  let j : V ⊓ W ⟶ W := homOfLE inf_le_right
  rw [← rationalFunction_map M t hW i, ← rationalFunction_map M e hU i,
    eq_trivializationCoordinate_smul_map_trivializationGenerator M t j (M.presheaf.map i.op s),
    rationalFunction_smul, rationalFunction_smul, rationalFunction_map, rationalFunction_map,
    rationalFunction_trivializationGenerator, ht, mul_one, mul_left_comm, Units.mul_inv, mul_one]

end AlgebraicGeometry.Scheme.Modules
