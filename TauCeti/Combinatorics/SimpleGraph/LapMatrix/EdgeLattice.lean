/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.IncMatrix.Oriented
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.CriticalGroup
public import TauCeti.LinearAlgebra.IntegralLattice.Unit
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction
import TauCeti.Combinatorics.Graph.Serre.Cycle.Basic
import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Primitive
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dual.Lemmas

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

/-- A flow is an integer edge function with zero incidence boundary. -/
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

variable [Fintype V]

/-- On a connected graph the integral incidence matrix maps onto the vectors of coordinate sum
zero. A walk from a fixed vertex supplies a preimage of each difference of vertex unit vectors. -/
theorem range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode (hG : G.Connected) :
    range (G.orientedIncMatrix O ℤ).mulVecLin = singleParityCheckCode ℤ V := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    rw [mem_singleParityCheckCode, Matrix.mulVecLin_apply, ← one_dotProduct,
      dotProduct_mulVec, ← mulVec_transpose, transpose_orientedIncMatrix_mulVec_one,
      zero_dotProduct]
  · intro f hf
    obtain ⟨q⟩ := hG.nonempty
    have hd (v : V) : Pi.single v 1 - Pi.single q 1 ∈
        range (G.orientedIncMatrix O ℤ).mulVecLin := by
      have hv : (G.toSerreGraph.supportGraph O.carrier).Reachable v q := by
        rw [O.supportGraph_toSerreGraph]
        exact hG.preconnected v q
      obtain ⟨c, hc⟩ := TauCeti.SerreGraph.single_sub_single_mem_range_incidenceBoundary
        (R := ℤ) hv
      have he := congrArg (Finsupp.linearEquivFunOnFinite ℤ ℤ V) hc
      simp only [map_sub, Finsupp.linearEquivFunOnFinite_single] at he
      refine ⟨Finsupp.equivFunOnFinite c, ?_⟩
      rw [Matrix.mulVecLin_apply, ← neg_neg (G.orientedIncMatrix O ℤ *ᵥ _),
        ← incidenceBoundary_eq_neg_mulVec, Equiv.symm_apply_apply]
      have he' : ⇑(G.toSerreGraph.incidenceBoundary O.carrier ℤ c) =
          Pi.single q 1 - Pi.single v 1 := he
      rw [he', neg_sub]
    rw [mem_singleParityCheckCode] at hf
    have hsum : ∑ v, f v • (Pi.single v 1 - Pi.single q 1) = f := by
      simp_rw [smul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_smul, hf, zero_smul, sub_zero]
      simpa using (Pi.basisFun ℤ V).sum_repr f
    rw [← hsum]
    exact Submodule.sum_mem _ fun v _ ↦ Submodule.smul_mem _ _ (hd v)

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

private theorem integralForm_cut (f : V → ℤ) (z : unitLattice O.carrier) :
    (unitLattice O.carrier).integralForm
        (unitLatticeCarrierEquiv O.carrier ((G.orientedIncMatrix O ℤ)ᵀ *ᵥ f)) z =
      f ⬝ᵥ (G.orientedIncMatrix O ℤ *ᵥ (unitLatticeCarrierEquiv O.carrier).symm z) := by
  obtain ⟨w, rfl⟩ := (unitLatticeCarrierEquiv O.carrier).surjective z
  rw [LinearEquiv.symm_apply_apply, integralForm_unitLatticeCarrierEquiv,
    ← dotProduct, dotProduct_comm, dotProduct_transpose_mulVec]

/-- The flows are the integral orthogonal complement of the cuts. -/
theorem orthogonal_cutSubmodule :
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

omit [Fintype V] in
private theorem range_dualMap_mulVecLin_orientedIncMatrix [Finite V] (hG : G.Connected) :
    range (G.orientedIncMatrix O ℤ).mulVecLin.dualMap =
      (ker (G.orientedIncMatrix O ℤ).mulVecLin).dualAnnihilator := by
  let := Fintype.ofFinite V
  apply range_dualMap_eq_dualAnnihilator_ker_of_subtype_range_surjective
  rw [G.range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode O hG]
  obtain ⟨q⟩ := hG.nonempty
  let e := singleParityCheckCodeEquiv ℤ q
  let p : (V → ℤ) →ₗ[ℤ] ({i : V // i ≠ q} → ℤ) := LinearMap.pi fun i ↦ LinearMap.proj i.val
  intro f
  refine ⟨(f.comp e.symm.toLinearMap).comp p, ?_⟩
  ext z
  have hp : p ((singleParityCheckCode ℤ V).subtype z) = e z :=
    funext fun i ↦ (singleParityCheckCodeEquiv_apply ℤ q z i).symm
  exact congrArg f ((congrArg e.symm hp).trans (e.symm_apply_apply z))

/-- For a connected graph, the cuts are the integral orthogonal complement of the flows. -/
theorem orthogonal_flowSubmodule (hG : G.Connected) :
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
        rw [G.mem_flowSubmodule_iff O, show (unitLatticeCarrierEquiv O.carrier).symm (e w) = w
          from e.symm_apply_apply w]
        exact mem_ker.mp hw
      have h := hz (e w) hw'
      rw [← e.apply_symm_apply z, integralForm_unitLatticeCarrierEquiv] at h
      simpa [dotProductEquiv_apply_apply, dotProduct, mul_comm] using h
    rw [← G.range_dualMap_mulVecLin_orientedIncMatrix O hG] at hd
    obtain ⟨φ, hφ⟩ := hd
    obtain ⟨v, rfl⟩ := (dotProductEquiv ℤ V).surjective φ
    refine ⟨v, (dotProductEquiv ℤ O.carrier).injective ?_⟩
    apply LinearMap.ext
    intro w
    have h := LinearMap.congr_fun hφ w
    simpa only [LinearMap.dualMap_apply, Matrix.mulVecLin_apply, dotProductEquiv_apply_apply,
      dotProduct_comm (Bᵀ *ᵥ v) w, dotProduct_transpose_mulVec, B] using h
  · rintro ⟨v, hv⟩ w hw
    rw [(unitLattice O.carrier).isSymm_integralForm.eq, ← e.apply_symm_apply z, ← hv,
      G.integralForm_cut O, (G.mem_flowSubmodule_iff O).mp hw, dotProduct_zero]

variable [DecidableRel G.Adj]

/-- The critical group is the integer edge lattice modulo the cut and flow submodules.
The map to the critical group is induced by the oriented incidence matrix. -/
noncomputable def quotientCutSupFlowEquivCriticalGroup (hG : G.Connected) :
    (unitLattice O.carrier ⧸ (G.cutSubmodule O ⊔ G.flowSubmodule O)) ≃ₗ[ℤ] G.criticalGroup := by
  let B := (G.orientedIncMatrix O ℤ).mulVecLin
  let P := singleParityCheckCode ℤ V
  let L := range (G.lapMatrix ℤ).mulVecLin
  let e := unitLatticeCarrierEquiv O.carrier
  have hr : range B = P := G.range_mulVecLin_orientedIncMatrix_eq_singleParityCheckCode O hG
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
  have hq : ker ((L.comap P.subtype).mkQ.comp f) = G.cutSubmodule O ⊔ G.flowSubmodule O := by
    rw [ker_comp, Submodule.ker_mkQ, ← hmap, Submodule.comap_map_eq, hker]
  exact (Submodule.Quotient.equiv _ _ (LinearEquiv.refl ℤ _) (by simp [hq])).trans
    (((L.comap P.subtype).mkQ.comp f).quotKerEquivOfSurjective
      ((L.comap P.subtype).mkQ_surjective.comp hf))

/-- For a connected graph, the critical group is isomorphic to the discriminant groups of both
the cut lattice and the flow lattice. -/
theorem nonempty_criticalGroup_addEquiv_dual (hG : G.Connected) :
    Nonempty (G.criticalGroup ≃+ (G.cutLattice O).DiscriminantGroup) ∧
      Nonempty (G.criticalGroup ≃+ (G.flowLattice O).DiscriminantGroup) := by
  let L := unitLattice O.carrier
  let C := G.cutSubmodule O
  let F := G.flowSubmodule O
  have ha : L.norm.Anisotropic := by
    rw [IntegralLattice.norm_def]
    exact (isPosDef_unitLattice O.carrier).anisotropic
  let : (L.restrict C).IsNondegenerate := isNondegenerate_of_anisotropic (anisotropic_restrict ha C)
  let : (L.restrict F).IsNondegenerate := isNondegenerate_of_anisotropic (anisotropic_restrict ha F)
  have hC : Module.IsTorsionFree ℤ (L ⧸ C) :=
    Eq.mp (congrArg (fun S : Submodule ℤ L ↦ Module.IsTorsionFree ℤ (L ⧸ S))
      (G.orthogonal_flowSubmodule O hG))
      inferInstance
  have hF : Module.IsTorsionFree ℤ (L ⧸ F) :=
    Eq.mp (congrArg (fun S : Submodule ℤ L ↦ Module.IsTorsionFree ℤ (L ⧸ S))
      (G.orthogonal_cutSubmodule O))
      inferInstance
  have eC := (isUnimodular_unitLattice O.carrier).quotientSupOrthogonalEquivDiscriminantGroup C hC
  have eF := (isUnimodular_unitLattice O.carrier).quotientSupOrthogonalEquivDiscriminantGroup F hF
  rw [G.orthogonal_cutSubmodule O] at eC
  rw [G.orthogonal_flowSubmodule O hG, sup_comm] at eF
  let e := (G.quotientCutSupFlowEquivCriticalGroup O hG).symm
  rw [cutLattice_def, flowLattice_def]
  exact ⟨⟨(e.trans eC).toAddEquiv⟩, ⟨(e.trans eF).toAddEquiv⟩⟩

end SimpleGraph
