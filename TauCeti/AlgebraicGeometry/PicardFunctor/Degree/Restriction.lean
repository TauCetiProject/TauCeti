/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.PicardFunctor.Degree.AtPoint
import TauCeti.CategoryTheory.Sites.EpiMono

/-!
# Reduction kernels of the Picard fppf sheaf

A section that restricts to zero along a surjective map of test schemes has degree
zero at every point. The inclusion of the degree-zero Picard sheaf therefore
induces an additive equivalence on restriction kernels.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) {T U : Over S} (i : U ⟶ T) [Surjective i.left]

variable [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]

private theorem map_ker_relativePicardDegreeZeroFppfSheafι :
    (((relativePicardDegreeZeroFppfSheaf f).obj.map i.op).hom.ker).map
        ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T)).hom =
      ((relativePicardFppfSheaf f).obj.map i.op).hom.ker := by
  let j := (relativePicardDegreeZeroFppfSheafι f).hom
  let φ := ((relativePicardFppfSheaf f).obj.map i.op).hom
  let ψ := ((relativePicardDegreeZeroFppfSheaf f).obj.map i.op).hom
  have natural (a : (relativePicardDegreeZeroFppfSheaf f).obj.obj (op T)) :
      φ (j.app (op T) a) = j.app (op U) (ψ a) :=
    (NatTrans.naturality_apply j i.op a).symm
  ext b
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (natural a).trans (by rw [AddMonoidHom.mem_ker.mp ha, map_zero])
  intro hb
  have hb' : b ∈ (relativePicardDegreeFppfSubfunctor f 0).obj (op T) := by
    apply (relativePicardFppfSheaf_map_mem_relativePicardDegreeFppfSubfunctor_iff f i 0 b).mp
    have hb0 : (relativePicardFppfSheaf f).obj.map i.op b = 0 := AddMonoidHom.mem_ker.mp hb
    rw [hb0]
    exact zero_mem_relativePicardDegreeFppfSubfunctor_obj f _
  let a := (relativePicardDegreeZeroFppfSheafIso f).inv.app (op T) ⟨b, hb'⟩
  have ha : j.app (op T) a = b :=
    relativePicardDegreeZeroFppfSheafι_hom_app_relativePicardDegreeZeroFppfSheafIso_inv_app f _
  have har : a ∈ ψ.ker := by
    apply Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op U)
    rw [← natural, ha, AddMonoidHom.mem_ker.mp hb, map_zero]
  exact ⟨a, har, ha⟩

/-- The inclusion of the degree-zero fppf Picard sheaf identifies the two restriction kernels
along a surjective map of test schemes. -/
def relativePicardDegreeZeroFppfRestrictionKerAddEquiv :
    ((relativePicardDegreeZeroFppfSheaf f).obj.map i.op).hom.ker ≃+
      ((relativePicardFppfSheaf f).obj.map i.op).hom.ker :=
  (((relativePicardDegreeZeroFppfSheaf f).obj.map i.op).hom.ker.equivMapOfInjective
    ((relativePicardDegreeZeroFppfSheafι f).hom.app (op T)).hom
    (Sheaf.injective_app_of_mono (relativePicardDegreeZeroFppfSheafι f) (op T))).trans
      (AddEquiv.addSubgroupCongr (map_ker_relativePicardDegreeZeroFppfSheafι f i))

/-- The restriction-kernel comparison sends a degree-zero class to its underlying Picard class. -/
@[simp]
theorem relativePicardDegreeZeroFppfRestrictionKerAddEquiv_apply_val
    (a : ((relativePicardDegreeZeroFppfSheaf f).obj.map i.op).hom.ker) :
    (relativePicardDegreeZeroFppfRestrictionKerAddEquiv f i a).val =
      (relativePicardDegreeZeroFppfSheafι f).hom.app (op T) a.val := by
  simp only [relativePicardDegreeZeroFppfRestrictionKerAddEquiv, AddEquiv.trans_apply,
    AddEquiv.addSubgroupCongr_apply, AddSubgroup.coe_equivMapOfInjective_apply]

namespace relativePicardDegreeZeroFppfSheafι

/-- The underlying Picard class of the inverse image is the original class. -/
@[simp]
theorem hom_app_relativePicardDegreeZeroFppfRestrictionKerAddEquiv_symm_apply_val
    (b : ((relativePicardFppfSheaf f).obj.map i.op).hom.ker) :
    (relativePicardDegreeZeroFppfSheafι f).hom.app (op T)
        ((relativePicardDegreeZeroFppfRestrictionKerAddEquiv f i).symm b).val = b.val := by
  rw [← relativePicardDegreeZeroFppfRestrictionKerAddEquiv_apply_val, AddEquiv.apply_symm_apply]

end relativePicardDegreeZeroFppfSheafι

end TauCeti.AlgebraicGeometry
