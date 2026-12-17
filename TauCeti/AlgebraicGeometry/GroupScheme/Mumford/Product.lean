/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon

/-!
# The Mumford kernel on a product

The kernel of the Mumford correspondence on a product of monoid schemes is the group of
pairs of classes in the factor kernels whose unit restrictions agree. The inverse of
restriction to the two axes tensors the two classes pulled back along the projections and
divides by the pullback of their common unit restriction. When the base Picard group is
trivial, the kernel is the direct product of the two factor kernels.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.GroupScheme

universe u

variable {S : Scheme.{u}} (G H : Over S) [MonObj G] [MonObj H]

/-- For a class in the Mumford kernel on `G ×ₛ H`, the two restrictions, pulled back along
the projections, multiply to the class times the pullback of its unit restriction. -/
theorem pullback_fst_axis_mul_pullback_snd_axis_eq_of_mem_ker_mumfordClass
    {c : LineBundleClass (G ⊗ H).left} (hc : c ∈ (mumfordClass (G ⊗ H)).ker) :
    LineBundleClass.pullback (fst G H).left
        (LineBundleClass.pullback (lift (𝟙 G) (1 : G ⟶ H)).left c) *
      LineBundleClass.pullback (snd G H).left
        (LineBundleClass.pullback (lift (1 : H ⟶ G) (𝟙 H)).left c) =
      c * LineBundleClass.pullback (G ⊗ H).hom
        (LineBundleClass.pullback η[G ⊗ H].left c) := by
  have h := pullback_mul_mul_pullback_one_of_mem_ker_mumfordClass hc
    (fst G H ≫ lift (𝟙 G) (1 : G ⟶ H)) (snd G H ≫ lift (1 : H ⟶ G) (𝟙 H))
  rw [fst_comp_lift_mul_snd_comp_lift_eq_id, Over.id_left, LineBundleClass.pullback_id,
    LineBundleClass.pullback_one_point_eq] at h
  simpa only [Over.comp_left, LineBundleClass.pullback_comp] using h.symm

/-- Restriction to the first axis preserves the unit restriction of a class on the product. -/
theorem pullback_unit_pullback_axis_fst (c : LineBundleClass (G ⊗ H).left) :
    LineBundleClass.pullback η[G].left
        (LineBundleClass.pullback (lift (𝟙 G) (1 : G ⟶ H)).left c) =
      LineBundleClass.pullback η[G ⊗ H].left c := by
  rw [LineBundleClass.pullback_comp, ← Over.comp_left, IsMonHom.one_hom]

/-- Restriction to the second axis preserves the unit restriction of a class on the product. -/
theorem pullback_unit_pullback_axis_snd (c : LineBundleClass (G ⊗ H).left) :
    LineBundleClass.pullback η[H].left
        (LineBundleClass.pullback (lift (1 : H ⟶ G) (𝟙 H)).left c) =
      LineBundleClass.pullback η[G ⊗ H].left c := by
  rw [LineBundleClass.pullback_comp, ← Over.comp_left, IsMonHom.one_hom]

omit [MonObj G] in
/-- Restricting normalized projection pullbacks to the first axis keeps the first class and
pulls the second class back along its unit point. -/
theorem pullback_axis_fst_mul_div (a : LineBundleClass G.left) (b : LineBundleClass H.left)
    (x : LineBundleClass S) :
    LineBundleClass.pullback (lift (𝟙 G) (1 : G ⟶ H)).left
        ((LineBundleClass.pullback (fst G H).left a *
          LineBundleClass.pullback (snd G H).left b) / LineBundleClass.pullback (G ⊗ H).hom x) =
      a * LineBundleClass.pullback G.hom (LineBundleClass.pullback η[H].left b) /
        LineBundleClass.pullback G.hom x := by
  simp only [LineBundleClass.pullback_div, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp]
  rw [Over.w]
  simp only [← Over.comp_left, lift_fst, lift_snd, Over.id_left, LineBundleClass.pullback_id,
    LineBundleClass.pullback_one_point_eq, LineBundleClass.pullback_comp]

omit [MonObj H] in
/-- Restricting normalized projection pullbacks to the second axis keeps the second class and
pulls the first class back along its unit point. -/
theorem pullback_axis_snd_mul_div (a : LineBundleClass G.left) (b : LineBundleClass H.left)
    (x : LineBundleClass S) :
    LineBundleClass.pullback (lift (1 : H ⟶ G) (𝟙 H)).left
        ((LineBundleClass.pullback (fst G H).left a *
          LineBundleClass.pullback (snd G H).left b) / LineBundleClass.pullback (G ⊗ H).hom x) =
      LineBundleClass.pullback H.hom (LineBundleClass.pullback η[G].left a) * b /
        LineBundleClass.pullback H.hom x := by
  simp only [LineBundleClass.pullback_div, LineBundleClass.pullback_mul,
    LineBundleClass.pullback_comp]
  rw [Over.w]
  simp only [← Over.comp_left, lift_fst, lift_snd, Over.id_left, LineBundleClass.pullback_id,
    LineBundleClass.pullback_one_point_eq, LineBundleClass.pullback_comp]

/-- Pairs of classes in the two Mumford kernels whose pullbacks along the units agree. -/
noncomputable def compatibleMumfordKernelPairs :
    Subgroup ((mumfordClass G).ker × (mumfordClass H).ker) :=
  ((LineBundleClass.pullbackHom η[G].left).comp
    ((mumfordClass G).ker.subtype.comp (MonoidHom.fst _ _))).eqLocus
      ((LineBundleClass.pullbackHom η[H].left).comp
        ((mumfordClass H).ker.subtype.comp (MonoidHom.snd _ _)))

/-- Membership in the compatible-pair subgroup means equality on the unit sections. -/
@[simp]
theorem mem_compatibleMumfordKernelPairs (p : (mumfordClass G).ker × (mumfordClass H).ker) :
    p ∈ compatibleMumfordKernelPairs G H ↔
      LineBundleClass.pullback η[G].left p.1.val =
        LineBundleClass.pullback η[H].left p.2.val := by
  -- The subgroup equalizer adds inverse closure to the submonoid equalizer.
  rw [compatibleMumfordKernelPairs, ← Subgroup.mem_toSubmonoid, MonoidHom.eqLocus,
    MonoidHom.mem_eqLocusM]
  simp only [MonoidHom.comp_apply, LineBundleClass.pullbackHom_apply, Subgroup.subtype_apply,
    MonoidHom.coe_fst, MonoidHom.coe_snd]

/-- Restriction to the two axes identifies the Mumford kernel on a product with compatible pairs.
The inverse uses the projection pullbacks divided by the pullback of the common unit class. -/
noncomputable def kerMumfordClassCompatiblePairsMulEquiv :
    (mumfordClass (G ⊗ H)).ker ≃* compatibleMumfordKernelPairs G H where
  toFun c := ⟨(⟨_, pullback_mem_ker_mumfordClass (lift (𝟙 G) (1 : G ⟶ H)) c.property⟩,
    ⟨_, pullback_mem_ker_mumfordClass (lift (1 : H ⟶ G) (𝟙 H)) c.property⟩), by
      rw [mem_compatibleMumfordKernelPairs]
      dsimp only
      rw [pullback_unit_pullback_axis_fst, pullback_unit_pullback_axis_snd]⟩
  invFun p := ⟨_, Subgroup.div_mem _
    (Subgroup.mul_mem _ (pullback_mem_ker_mumfordClass (fst G H) p.val.1.property)
      (pullback_mem_ker_mumfordClass (snd G H) p.val.2.property))
    (pullback_hom_mem_ker_mumfordClass (LineBundleClass.pullback η[G].left p.val.1.val))⟩
  left_inv c := by
    apply Subtype.ext
    dsimp only
    rw [pullback_fst_axis_mul_pullback_snd_axis_eq_of_mem_ker_mumfordClass G H c.property,
      pullback_unit_pullback_axis_fst, mul_div_cancel_right]
  right_inv p := by
    have hp := (mem_compatibleMumfordKernelPairs G H p.val).mp p.property
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext
    · dsimp only
      rw [pullback_axis_fst_mul_div, ← hp, mul_div_cancel_right]
    · dsimp only
      rw [pullback_axis_snd_mul_div, mul_comm, mul_div_cancel_right]
  map_mul' c d := by
    apply Subtype.ext
    apply Prod.ext <;> apply Subtype.ext <;> exact LineBundleClass.pullback_mul _ _ _

/-- The first component of the compatible-pair equivalence restricts to the first axis. -/
@[simp↓]
theorem kerMumfordClassCompatiblePairsMulEquiv_apply_fst (c : (mumfordClass (G ⊗ H)).ker) :
    ((kerMumfordClassCompatiblePairsMulEquiv G H c).val.1).val =
      LineBundleClass.pullback (lift (𝟙 G) (1 : G ⟶ H)).left c.val := (rfl)

/-- The second component of the compatible-pair equivalence restricts to the second axis. -/
@[simp↓]
theorem kerMumfordClassCompatiblePairsMulEquiv_apply_snd (c : (mumfordClass (G ⊗ H)).ker) :
    ((kerMumfordClassCompatiblePairsMulEquiv G H c).val.2).val =
      LineBundleClass.pullback (lift (1 : H ⟶ G) (𝟙 H)).left c.val := (rfl)

/-- The inverse compatible-pair equivalence reconstructs the class on the product with the
common unit restriction divided out. -/
@[simp↓]
theorem kerMumfordClassCompatiblePairsMulEquiv_symm_apply
    (p : compatibleMumfordKernelPairs G H) :
    ((kerMumfordClassCompatiblePairsMulEquiv G H).symm p).val =
      (LineBundleClass.pullback (fst G H).left p.val.1.val *
          LineBundleClass.pullback (snd G H).left p.val.2.val) /
        LineBundleClass.pullback (G ⊗ H).hom (LineBundleClass.pullback η[G].left p.val.1.val) :=
  (rfl)

/-- Over a base with trivial Picard group, restriction to the axes identifies the Mumford kernel
on a product with the direct product of the factor kernels. -/
noncomputable def kerMumfordClassProdMulEquiv [Subsingleton (LineBundleClass S)] :
    (mumfordClass (G ⊗ H)).ker ≃* (mumfordClass G).ker × (mumfordClass H).ker := by
  have : Subsingleton (LineBundleClass (𝟙_ (Over S)).left) := by
    rw [Over.tensorUnit_left]
    infer_instance
  have h : compatibleMumfordKernelPairs G H = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun p ↦
      (mem_compatibleMumfordKernelPairs G H p).mpr (Subsingleton.elim _ _)
  exact (kerMumfordClassCompatiblePairsMulEquiv G H).trans
    ((MulEquiv.subgroupCongr h).trans Subgroup.topEquiv)

/-- The first component of the product equivalence restricts to the first axis. -/
@[simp↓]
theorem kerMumfordClassProdMulEquiv_apply_fst [Subsingleton (LineBundleClass S)]
    (c : (mumfordClass (G ⊗ H)).ker) :
    ((kerMumfordClassProdMulEquiv G H c).1).val =
      LineBundleClass.pullback (lift (𝟙 G) (1 : G ⟶ H)).left c.val := (rfl)

/-- The second component of the product equivalence restricts to the second axis. -/
@[simp↓]
theorem kerMumfordClassProdMulEquiv_apply_snd [Subsingleton (LineBundleClass S)]
    (c : (mumfordClass (G ⊗ H)).ker) :
    ((kerMumfordClassProdMulEquiv G H c).2).val =
      LineBundleClass.pullback (lift (1 : H ⟶ G) (𝟙 H)).left c.val := (rfl)

/-- The inverse product equivalence reconstructs the class by multiplying the projection
pullbacks and dividing by the base pullback of the common unit restriction. -/
@[simp↓]
theorem kerMumfordClassProdMulEquiv_symm_apply [Subsingleton (LineBundleClass S)]
    (p : (mumfordClass G).ker × (mumfordClass H).ker) :
    ((kerMumfordClassProdMulEquiv G H).symm p).val =
      (LineBundleClass.pullback (fst G H).left p.1.val *
          LineBundleClass.pullback (snd G H).left p.2.val) /
        LineBundleClass.pullback (G ⊗ H).hom (LineBundleClass.pullback η[G].left p.1.val) := (rfl)

end TauCeti.GroupScheme
