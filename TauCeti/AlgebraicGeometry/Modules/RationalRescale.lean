/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.RationalEmbedding
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis

/-!
# Rescaling a rational trivialization of a line bundle

Every unit of the generic stalk can be used to change the coordinates of a line bundle.
Represent its inverse by a unit on a nonempty open and multiply the original basis by
that unit on the common domain.
-/

public section

open CategoryTheory Opposite Set TopologicalSpace TauCeti.AlgebraicGeometry
universe u
namespace AlgebraicGeometry.Scheme.Modules
variable {X : Scheme.{u}} [IrreducibleSpace X] (M : X.Modules)
  {U : X.Opens} (e : SheafOfModules.free (R := X.ringCatSheaf.over U) PUnit ≅ M.over U)
  (hU : Dense (U : Set X))

omit [IrreducibleSpace X] in
/-- Multiplication by a regular unit on a smaller open gives another local basis. -/
theorem exists_trivializationGenerator_eq_smul {W : X.Opens} (i : W ⟶ U)
    (b : Γ(X, W)) (hb : IsUnit b) :
    ∃ t : SheafOfModules.free (R := X.ringCatSheaf.over W) PUnit ≅ M.over W,
      trivializationGenerator M t = b • M.presheaf.map i.op (trivializationGenerator M e) := by
  let s := b • M.presheaf.map i.op (trivializationGenerator M e)
  have hs (T : X.Opens) (j : T ⟶ W) :
      Function.Bijective fun a : Γ(X, T) ↦ a • M.presheaf.map j.op s := by
    let l := trivializationCoordinate M e (j ≫ i)
    apply (Function.Bijective.of_comp_iff' l.bijective _).mp
    have hu := hb.map (X.presheaf.map j.op).hom
    simpa only [Function.comp_def, l, s, LinearEquiv.map_smul, M.map_smul,
      ← Functor.map_comp_apply, ← op_comp, trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one] using (IsUnit.isUnit_iff_mulRight_bijective.mp hu)
  let f := TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul s hs
  refine ⟨TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ f, ?_⟩
  rw [trivializationGenerator_freePUnitIsoUnit_trans]
  -- The sheaf on the slice uses M.val.map. On underlying sections over T this
  -- is the same restriction as M.presheaf.map, with the module action forgotten.
  rw [show f.hom.val.app (op (Over.mk (𝟙 W))) (1 : Γ(X, W)) =
      (1 : Γ(X, W)) • M.presheaf.map (𝟙 W).op s from
    TauCeti.SheafOfModules.unitOverIsoOfBijectiveSMul_hom_val_app s hs (Over.mk (𝟙 W)) 1]
  simp [s]

omit [IrreducibleSpace X] in
include hU in
/-- On the common domain, a section is a multiple of the restricted basis section. -/
theorem exists_restrict_eq_smul_trivializationGenerator {V : X.Opens} [Nonempty V]
    (s : Γ(M, V)) :
    ∃ (W : X.Opens) (_ : Nonempty W) (i : W ⟶ V) (j : W ⟶ U) (r : Γ(X, W)),
      M.presheaf.map i.op s = r • M.presheaf.map j.op (trivializationGenerator M e) := by
  have h : Nonempty (V ⊓ U : X.Opens) := Opens.nonempty_coeSort.mpr
    (hU.inter_open_nonempty V V.isOpen (Opens.nonempty_coeSort.mp ‹_›))
  let i : V ⊓ U ⟶ V := homOfLE inf_le_left
  let j : V ⊓ U ⟶ U := homOfLE inf_le_right
  obtain ⟨r, hr, -⟩ := existsUnique_eq_smul_map_trivializationGenerator M e j
    (M.presheaf.map i.op s)
  exact ⟨_, h, i, j, r, hr⟩

/-- A prescribed unit of the generic stalk occurs as the coordinate of a local basis. -/
theorem exists_trivializationGenerator_rationalFunction_eq (c : X.functionFieldˣ) :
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
  obtain ⟨W, h, t, ht⟩ := M.exists_trivializationGenerator_rationalFunction_eq e hU c⁻¹
  have hW := W.isOpen.dense (Opens.nonempty_coeSort.mp h)
  refine ⟨W, t, hW, fun V hV s ↦ ?_⟩
  obtain ⟨T, _, i, j, r, hr⟩ := M.exists_restrict_eq_smul_trivializationGenerator t hW s
  rw [← rationalFunction_map M t hW i, ← rationalFunction_map M e hU i, hr]
  simp only [rationalFunction_smul, rationalFunction_map, rationalFunction_trivializationGenerator,
    ht, mul_one]
  rw [mul_left_comm, Units.mul_inv, mul_one]

end AlgebraicGeometry.Scheme.Modules
