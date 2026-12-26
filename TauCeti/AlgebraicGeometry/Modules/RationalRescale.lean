/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding

/-!
# Rescaling a rational trivialization of a line bundle

Every unit of the generic stalk occurs as the rational coordinate of a local basis
section. For any such unit `c`, there is also a rational trivialization in which the
coordinates of all sections are `c` times their original coordinates.
-/

public section

open CategoryTheory Opposite Set TopologicalSpace TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} [IrreducibleSpace X] (M : X.Modules)
  {U : X.Opens} (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set X))

/-- A prescribed unit of the generic stalk occurs as the coordinate of a local basis. -/
theorem exists_rationalFunction_trivializationGenerator_eq (c : X.functionFieldˣ) :
    ∃ (W : X.Opens) (_ : Nonempty W)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W),
      rationalFunction M e hU W (trivializationGenerator M t) = c := by
  obtain ⟨T, hT, g, hg⟩ := X.presheaf.exists_germ_eq (c : X.functionField)
  obtain ⟨V, l, hv, hunit⟩ := X.toRingedSpace.isUnit_res_of_isUnit_germ T g (genericPoint X)
    hT (hg.symm ▸ c.isUnit)
  have hV : Nonempty V := ⟨⟨_, hv⟩⟩
  let a : Γ(X, V) := X.presheaf.map l.op g
  have ha : X.germToFunctionField V a = c :=
    (X.presheaf.germ_res_apply l (genericPoint X) hv g).trans hg
  let W := V ⊓ U
  have : Nonempty W := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp hV))
  have : Nonempty U := Opens.nonempty_coeSort.mpr hU.nonempty
  let i : W ⟶ U := homOfLE inf_le_right
  let j : W ⟶ V := homOfLE inf_le_left
  let b : Γ(X, W) := X.presheaf.map j.op a
  obtain ⟨t, ht⟩ := M.exists_trivializationGenerator_eq_smul e i b
    (hunit.map (X.presheaf.map j.op).hom)
  refine ⟨W, inferInstance, t, ?_⟩
  rw [ht, rationalFunction_smul, rationalFunction_map, rationalFunction_trivializationGenerator,
    mul_one]
  exact (X.presheaf.germ_res_apply j (genericPoint X) (Scheme.genericPoint_mem W) a).trans ha

/-- Rescale all rational coordinates of local sections by one unit of the generic stalk. -/
theorem exists_rationalFunction_eq_mul_rationalFunction (c : X.functionFieldˣ) :
    ∃ (W : X.Opens)
      (t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W)
      (hW : Dense (W : Set X)), ∀ (V : X.Opens) [Nonempty V] (s : Γ(M, V)),
        rationalFunction M t hW V s = c * rationalFunction M e hU V s := by
  obtain ⟨W, h, t, ht⟩ := M.exists_rationalFunction_trivializationGenerator_eq e hU c⁻¹
  have hW := W.isOpen.dense (Opens.nonempty_coeSort.mp h)
  refine ⟨W, t, hW, fun V hV s ↦ ?_⟩
  obtain ⟨T, _, i, j, r, hr⟩ := M.exists_restrict_eq_smul_trivializationGenerator t hW s
  rw [← rationalFunction_map M t hW i, ← rationalFunction_map M e hU i, hr]
  simp only [rationalFunction_smul, rationalFunction_map, rationalFunction_trivializationGenerator,
    ht, mul_one]
  rw [mul_left_comm, Units.mul_inv, mul_one]

end AlgebraicGeometry.Scheme.Modules
