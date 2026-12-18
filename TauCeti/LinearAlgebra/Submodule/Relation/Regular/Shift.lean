/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Submodule.Relation.Regular.Map

/-!
# Cyclic shifts of linear relations

Cut a periodic word into two pieces, acting by relations A from M to N and B from N to M.
Moving the cut past A exchanges the composites AB and BA (written in traversal order).
The relation A gives a canonical linear equivalence of their regular quotients. Moving
the cut past B as well acts by the original monodromy.

The argument applies to arbitrary modules. The rolling rules for least and greatest
fixed points transport the two chain spaces. On bi-infinite chains a single step
then preserves and reflects membership in the denominator of the regular quotient.

See W. Crawley-Boevey, *Classification of modules for infinite-dimensional string
algebras*, §§4, 6–7. The two projections defining the shift are in
`TauCeti.LinearAlgebra.Submodule.Relation.Regular.Basic`.
-/

public section

namespace Submodule

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] (A : Submodule R (M × N)) (B : Submodule R (N × M))

/-- Traversing both pieces of the period acts by the regular automorphism. -/
@[simp]
theorem relRegularShift_relRegularShift (z : (A.relComp B).RelRegular) :
    B.relRegularShift A (A.relRegularShift B z) = (A.relComp B).relRegularEquiv z := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := A.exists_relSharp_shift_succ B x.property
  obtain ⟨w, hw, hyw⟩ := B.exists_relSharp_shift_succ A hy
  rw [A.relRegularShift_apply_mk B (y := ⟨y, hy⟩) hxy,
    B.relRegularShift_apply_mk A (y := ⟨w, hw⟩) hyw]
  exact ((A.relComp B).relRegularEquiv_apply_mk (mem_relComp.mpr ⟨y, hxy, hyw⟩)).symm

/-- Cyclically shifting the period intertwines the monodromies. -/
theorem relRegularShift_relRegularEquiv (z : (A.relComp B).RelRegular) :
    A.relRegularShift B ((A.relComp B).relRegularEquiv z) =
      (B.relComp A).relRegularEquiv (A.relRegularShift B z) := by
  rw [← A.relRegularShift_relRegularShift B, B.relRegularShift_relRegularShift A]

/-- A pair of maps preserving the two pieces gives a commuting square of shifts. -/
theorem relRegularShift_relRegularMap {M' N' : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup N'] [Module R N'] {A' : Submodule R (M' × N')} {B' : Submodule R (N' × M')}
    {f : M →ₗ[R] M'} {g : N →ₗ[R] N'} (hA : A.RelMapsTo A' f g) (hB : B.RelMapsTo B' g f)
    (z : (A.relComp B).RelRegular) :
    A'.relRegularShift B' ((A.relComp B).relRegularMap (A'.relComp B') f (hA.relComp hB) z) =
      (B.relComp A).relRegularMap (B'.relComp A') g (hB.relComp hA) (A.relRegularShift B z) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨y, hy, hxy⟩ := A.exists_relSharp_shift_succ B x.property
  rw [A.relRegularShift_apply_mk B (y := ⟨y, hy⟩) hxy, relRegularMap_apply_mk,
    relRegularMap_apply_mk]
  exact A'.relRegularShift_apply_mk B' (relMapsTo_iff.mp hA hxy)

/-- Moving a cut across two consecutive pieces agrees with moving it across
their composite. The three transports only reassociate the period. -/
theorem relRegularShift_relComp {P : Type*} [AddCommGroup P] [Module R P]
    (F : Submodule R (M × N)) (G : Submodule R (N × P)) (H : Submodule R (P × M))
    (z : ((F.relComp G).relComp H).RelRegular) :
    (F.relComp G).relRegularShift H z =
      relRegularCongr (H.relComp_assoc F G)
        (G.relRegularShift (H.relComp F)
          (relRegularCongr (G.relComp_assoc H F)
            (F.relRegularShift (G.relComp H) (relRegularCongr (F.relComp_assoc G H) z)))) := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective _ z
  have hx : x.val ∈ (F.relComp (G.relComp H)).relSharp := by
    rw [← relComp_assoc]
    exact x.property
  obtain ⟨y, hy, hxy⟩ := F.exists_relSharp_shift_succ (G.relComp H) hx
  have hy' : y ∈ (G.relComp (H.relComp F)).relSharp := by
    rw [← relComp_assoc]
    exact hy
  obtain ⟨w, hw, hyw⟩ := G.exists_relSharp_shift_succ (H.relComp F) hy'
  rw [relRegularCongr_apply_mk, F.relRegularShift_apply_mk _ (y := ⟨y, hy⟩) hxy,
    relRegularCongr_apply_mk, G.relRegularShift_apply_mk _ (y := ⟨w, hw⟩) hyw,
    relRegularCongr_apply_mk]
  exact relRegularShift_apply_mk _ _ (mem_relComp.mpr ⟨y, hxy, hyw⟩)

/-- Reversing the period changes a shift across A into the inverse shift.
The transports identify inverse composites with composites in reverse order. -/
theorem relRegularShift_relInv (z : (B.relComp A).RelRegular) :
    A.relInv.relRegularShift B.relInv
        (relRegularCongr (B.relInv_relComp A) ((B.relComp A).relInvRegularEquiv.symm z)) =
      relRegularCongr (A.relInv_relComp B)
        ((A.relComp B).relInvRegularEquiv.symm ((A.relRegularShift B).symm z)) := by
  obtain ⟨y, rfl⟩ := Quotient.mk_surjective _ z
  obtain ⟨x, hx, hxy⟩ := A.exists_relSharp_shift_pred B y.property
  rw [A.relRegularShift_symm_apply_mk B (x := ⟨x, hx⟩) hxy,
    relInvRegularEquiv_symm_apply_mk, relInvRegularEquiv_symm_apply_mk,
    relRegularCongr_apply_mk, relRegularCongr_apply_mk]
  exact relRegularShift_apply_mk _ _ (mem_relInv.mpr hxy)

end Submodule
