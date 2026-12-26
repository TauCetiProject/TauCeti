/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Range
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.CriticalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Primitive
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.Matrix.Dual.Basic
import TauCeti.LinearAlgebra.Quotient.Basic

/-!
# Cut and flow lattices of a graph

The cut and flow lattices carry the dot product on the integer edge coordinates of an
oriented simple graph. The cuts are the image of the transpose of the incidence matrix,
and the flows are the kernel of that matrix. For a connected graph, both discriminant
groups are isomorphic to the critical group. The common presentation is the quotient of
the integer edge coordinates by the sum of the cut and flow submodules.

## References

* C. Godsil and G. Royle, *Algebraic Graph Theory*, §14.8 and §14.13.
-/

public section

open Matrix TauCeti TauCeti.IntegralLattice LinearMap

namespace SimpleGraph

variable {V : Type*} [DecidableEq V]
variable (G : SimpleGraph V) (O : DoubledQuiver.Orientation G) [Fintype O.carrier]

/-- The integral flow submodule in the standard edge lattice. -/
noncomputable def flowSubmodule : Submodule ℤ (unitLattice O.carrier) :=
  ker ((G.orientedIncMatrix O ℤ).mulVecLin.comp
    (unitLatticeCarrierEquiv O.carrier).symm.toLinearMap)

/-- A flow is an integer edge function killed by the oriented incidence matrix. -/
@[simp] theorem mem_flowSubmodule_iff {z : unitLattice O.carrier} :
    z ∈ G.flowSubmodule O ↔
      G.orientedIncMatrix O ℤ *ᵥ (unitLatticeCarrierEquiv O.carrier).symm z = 0 := by
  rw [flowSubmodule, mem_ker, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.mulVecLin_apply]

/-- Through the standard edge coordinates, the flow submodule is the integral cycle lattice of
the associated Serre graph. -/
theorem comap_flowSubmodule_eq_cycleLattice :
    (G.flowSubmodule O).comap
      ((Finsupp.linearEquivFunOnFinite ℤ ℤ O.carrier).trans
        (unitLatticeCarrierEquiv O.carrier)).toLinearMap =
      G.toSerreGraph.cycleLattice O.carrier := by
  rw [TauCeti.SerreGraph.cycleLattice_def, ker_incidenceBoundary_eq_comap]
  ext c
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    mem_flowSubmodule_iff, LinearEquiv.symm_apply_apply, mem_ker, Matrix.mulVecLin_apply]

/-- The flow lattice with the dot product in its own rational span. -/
noncomputable def flowLattice :=
  (unitLattice O.carrier).restrict (G.flowSubmodule O)

/-- The flow lattice is the restriction of the standard integral edge lattice to the flows. -/
theorem flowLattice_def :
    G.flowLattice O = (unitLattice O.carrier).restrict (G.flowSubmodule O) := (rfl)

/-- The flow submodule is primitive, so the integer edge lattice modulo flows is torsion-free. -/
theorem isTorsionFree_quotient_flowSubmodule :
    Module.IsTorsionFree ℤ (unitLattice O.carrier ⧸ G.flowSubmodule O) := by
  rw [flowSubmodule]
  infer_instance

/-- The integral flow lattice is nondegenerate. -/
instance instIsNondegenerateFlowLattice : (G.flowLattice O).IsNondegenerate := by
  rw [flowLattice_def]
  apply isNondegenerate_of_anisotropic (anisotropic_restrict ?_ _)
  rw [IntegralLattice.norm_def]
  exact (isPosDef_unitLattice O.carrier).anisotropic

variable [Fintype V]

/-- The integral cut submodule in the standard edge lattice. -/
noncomputable def cutSubmodule : Submodule ℤ (unitLattice O.carrier) :=
  (range (G.orientedIncMatrix O ℤ)ᵀ.mulVecLin).map
    (unitLatticeCarrierEquiv O.carrier).toLinearMap

/-- A cut is the transpose of the incidence matrix applied to an integer vertex function. -/
theorem mem_cutSubmodule_iff {z : unitLattice O.carrier} :
    z ∈ G.cutSubmodule O ↔
      ∃ f : V → ℤ,
        (G.orientedIncMatrix O ℤ)ᵀ *ᵥ f = (unitLatticeCarrierEquiv O.carrier).symm z := by
  rw [cutSubmodule, Submodule.mem_map_equiv, mem_range]
  simp only [Matrix.mulVecLin_apply]

/-- The cut lattice with the dot product in its own rational span. -/
noncomputable def cutLattice :=
  (unitLattice O.carrier).restrict (G.cutSubmodule O)

/-- The cut lattice is the restriction of the standard integral edge lattice to the cuts. -/
theorem cutLattice_def :
    G.cutLattice O = (unitLattice O.carrier).restrict (G.cutSubmodule O) := (rfl)

/-- The integral cut lattice is nondegenerate. -/
instance instIsNondegenerateCutLattice : (G.cutLattice O).IsNondegenerate := by
  rw [cutLattice_def]
  apply isNondegenerate_of_anisotropic (anisotropic_restrict ?_ _)
  rw [IntegralLattice.norm_def]
  exact (isPosDef_unitLattice O.carrier).anisotropic

private theorem integralForm_cut (f : V → ℤ) (z : unitLattice O.carrier) :
    (unitLattice O.carrier).integralForm
        (unitLatticeCarrierEquiv O.carrier ((G.orientedIncMatrix O ℤ)ᵀ *ᵥ f)) z =
      f ⬝ᵥ (G.orientedIncMatrix O ℤ *ᵥ (unitLatticeCarrierEquiv O.carrier).symm z) := by
  obtain ⟨w, rfl⟩ := (unitLatticeCarrierEquiv O.carrier).surjective z
  rw [LinearEquiv.symm_apply_apply, integralForm_unitLatticeCarrierEquiv,
    ← dotProduct, dotProduct_comm, dotProduct_transpose_mulVec]

/-- The flows are the integral orthogonal complement of the cuts. -/
@[simp] theorem orthogonal_cutSubmodule :
    (unitLattice O.carrier).integralForm.orthogonal (G.cutSubmodule O) = G.flowSubmodule O := by
  ext z
  rw [BilinForm.mem_orthogonal_iff, mem_flowSubmodule_iff]
  refine ⟨fun h ↦ ?_, fun h w hw ↦ ?_⟩
  · apply (dotProductEquiv ℤ V).injective
    apply LinearMap.ext
    intro v
    have hz := h (unitLatticeCarrierEquiv O.carrier ((G.orientedIncMatrix O ℤ)ᵀ *ᵥ v))
      ((G.mem_cutSubmodule_iff O).mpr ⟨v, by simp⟩)
    rw [G.integralForm_cut O] at hz
    simpa [dotProductEquiv_apply_apply, dotProduct_comm] using hz
  · obtain ⟨v, hv⟩ := (G.mem_cutSubmodule_iff O).mp hw
    rw [← (unitLatticeCarrierEquiv O.carrier).apply_symm_apply w, ← hv,
      G.integralForm_cut O, h, dotProduct_zero]

/-- The cuts are the integral orthogonal complement of the flows. -/
@[simp] theorem orthogonal_flowSubmodule :
    (unitLattice O.carrier).integralForm.orthogonal (G.flowSubmodule O) = G.cutSubmodule O := by
  let e := unitLatticeCarrierEquiv O.carrier
  let B := G.orientedIncMatrix O ℤ
  ext z
  rw [BilinForm.mem_orthogonal_iff, G.mem_cutSubmodule_iff O]
  constructor
  · intro hz
    have hd : dotProductEquiv ℤ O.carrier (e.symm z) ∈ (ker B.mulVecLin).dualAnnihilator := by
      rw [Submodule.mem_dualAnnihilator]
      intro w hw
      have hw' : e w ∈ G.flowSubmodule O := by
        simp only [G.mem_flowSubmodule_iff O, e, LinearEquiv.symm_apply_apply]
        exact mem_ker.mp hw
      have h := hz (e w) hw'
      rw [← e.apply_symm_apply z, integralForm_unitLatticeCarrierEquiv] at h
      simpa [dotProductEquiv_apply_apply, dotProduct, mul_comm] using h
    rw [← G.range_dualMap_mulVecLin_orientedIncMatrix O ℤ] at hd
    obtain ⟨φ, hφ⟩ := hd
    obtain ⟨v, rfl⟩ := (dotProductEquiv ℤ V).surjective φ
    exact ⟨v, (dotProductEquiv ℤ O.carrier).injective
      ((B.dotProductEquiv_transpose_mulVec v).trans hφ)⟩
  · rintro ⟨v, hv⟩ w hw
    rw [(unitLattice O.carrier).isSymm_integralForm.eq, ← e.apply_symm_apply z, ← hv,
      G.integralForm_cut O, (G.mem_flowSubmodule_iff O).mp hw, dotProduct_zero]

/-- The cut submodule is primitive, so the integer edge lattice modulo cuts is torsion-free. -/
theorem isTorsionFree_quotient_cutSubmodule :
    Module.IsTorsionFree ℤ (unitLattice O.carrier ⧸ G.cutSubmodule O) := by
  rw [← G.orthogonal_flowSubmodule O]
  infer_instance

variable [DecidableRel G.Adj]

/-- For a connected graph, the oriented incidence matrix induces an isomorphism from the
integer edge lattice modulo the sum of the cut and flow submodules to the critical group. -/
noncomputable def quotientCutSupFlowEquivCriticalGroup (hG : G.Connected) :
    (unitLattice O.carrier ⧸ (G.cutSubmodule O ⊔ G.flowSubmodule O)) ≃ₗ[ℤ] G.criticalGroup := by
  let B := (G.orientedIncMatrix O ℤ).mulVecLin
  let P := singleParityCheckCode ℤ V
  let L := range (G.lapMatrix ℤ).mulVecLin
  let e := unitLatticeCarrierEquiv O.carrier
  have hr : range B = P := G.range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode O ℤ hG
  let f := (B.comp e.symm.toLinearMap).codRestrict P fun x ↦ hr ▸ mem_range_self B (e.symm x)
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨v, hv⟩ := show x.val ∈ range B from hr.symm ▸ x.property
    exact ⟨e v, Subtype.ext (by simpa [f] using hv)⟩
  have hker : ker f = G.flowSubmodule O := by
    rw [LinearMap.ker_codRestrict, flowSubmodule]
  have hmap : (G.cutSubmodule O).map f = L.comap P.subtype := by
    have hcomp : B.comp (G.orientedIncMatrix O ℤ)ᵀ.mulVecLin = (G.lapMatrix ℤ).mulVecLin := by
      rw [← Matrix.mulVecLin_mul, orientedIncMatrix_mul_transpose]
    apply (Submodule.map_injective_of_injective P.injective_subtype)
    rw [← Submodule.map_comp, Submodule.map_comap_subtype, inf_eq_right.mpr
      (G.range_mulVecLin_lapMatrix_le_singleParityCheckCode)]
    have hf' : P.subtype.comp f = B.comp e.symm.toLinearMap :=
      LinearMap.subtype_comp_codRestrict _ _ _
    rw [hf', cutSubmodule, ← Submodule.map_comp,
      LinearMap.comp_assoc, LinearEquiv.symm_comp, LinearMap.comp_id, ← LinearMap.range_comp, hcomp]
  have hq : G.cutSubmodule O ⊔ G.flowSubmodule O = (L.comap P.subtype).comap f := by
    rw [← hmap, Submodule.comap_map_eq, hker]
  exact (Submodule.quotEquivOfEq _ _ hq).trans
    (f.quotientComapEquivOfSupEqTop _ (by rw [LinearMap.range_eq_top.mpr hf, top_sup_eq]))

/-- The cut–flow quotient equivalence sends the class of an edge vector `z` to the class of
`B *ᵥ z`, where `B` is the oriented incidence matrix. -/
@[simp] theorem quotientCutSupFlowEquivCriticalGroup_mk (hG : G.Connected)
    (z : unitLattice O.carrier) :
    G.quotientCutSupFlowEquivCriticalGroup O hG (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk
        ⟨G.orientedIncMatrix O ℤ *ᵥ (unitLatticeCarrierEquiv O.carrier).symm z, by
          rw [← G.range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode O ℤ hG]
          exact mem_range_self _ _⟩ := by
  simp only [quotientCutSupFlowEquivCriticalGroup, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, quotientComapEquivOfSupEqTop_mk]
  apply congrArg Submodule.Quotient.mk
  apply Subtype.ext
  simp only [codRestrict_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    Matrix.mulVecLin_apply]

/-- For a connected graph, the critical group is isomorphic to the discriminant groups of both
the cut lattice and the flow lattice. -/
theorem nonempty_criticalGroup_addEquiv_dual (hG : G.Connected) :
    Nonempty (G.criticalGroup ≃+ (G.cutLattice O).DiscriminantGroup) ∧
      Nonempty (G.criticalGroup ≃+ (G.flowLattice O).DiscriminantGroup) := by
  have : ((unitLattice O.carrier).restrict (G.cutSubmodule O)).IsNondegenerate := by
    rw [← G.cutLattice_def O]
    infer_instance
  have : ((unitLattice O.carrier).restrict (G.flowSubmodule O)).IsNondegenerate := by
    rw [← G.flowLattice_def O]
    infer_instance
  have eC := (isUnimodular_unitLattice O.carrier).quotientSupOrthogonalEquivDiscriminantGroup
    (G.cutSubmodule O) (G.isTorsionFree_quotient_cutSubmodule O)
  have eF := (isUnimodular_unitLattice O.carrier).quotientSupOrthogonalEquivDiscriminantGroup
    (G.flowSubmodule O) (G.isTorsionFree_quotient_flowSubmodule O)
  rw [G.orthogonal_cutSubmodule O] at eC
  rw [G.orthogonal_flowSubmodule O, sup_comm] at eF
  let e := (G.quotientCutSupFlowEquivCriticalGroup O hG).symm
  rw [cutLattice_def, flowLattice_def]
  exact ⟨⟨(e.trans eC).toAddEquiv⟩, ⟨(e.trans eF).toAddEquiv⟩⟩

end SimpleGraph
