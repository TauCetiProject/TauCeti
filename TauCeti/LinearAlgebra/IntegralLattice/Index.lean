/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

/-!
# The determinant of a full sublattice

Whenever two integral lattices share their ambient rational form and the carrier of one lies
inside the carrier of the other, their invariants differ by the square of the index:

```text
det(L) = det(M) · [M : L]²,      disc(L) = disc(M) · [M : L]².
```

Nondegeneracy is not needed: in the degenerate case both determinants vanish and the equalities
are `0 = 0`.

Extending carrier bases of the two lattices to bases of the ambient rational space, the index is
the absolute determinant of the change-of-basis matrix by `AddSubgroup.relIndex_eq_abs_det`,
while the Gram determinants differ by the square of that same determinant because a bilinear
form's matrix transforms by congruence.

## Main results

* `TauCeti.IntegralLattice.determinant_eq_mul_relIndex_sq` and
  `TauCeti.IntegralLattice.discriminant_eq_mul_relIndex_sq`: the determinant and the discriminant
  of a full sublattice scale by the square of the index.
* `TauCeti.IntegralLattice.discriminant_restrict_mul_natCard_quotient_sq`: the same scaling
  for two nested carrier submodules of finite relative index.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Matrix Module Submodule TensorProduct

namespace TauCeti

universe u

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

open Classical in
/-- **The signed determinant of a full sublattice scales by the square of the index.** If two
integral lattices share their ambient rational form and one carrier lies inside the other, the
determinant of the smaller carrier `L.carrier` is the determinant of the larger carrier
`M.carrier` times the square of the index `[M : L]`. -/
theorem determinant_eq_mul_relIndex_sq (L M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier) :
    L.determinant =
      M.determinant * (L.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup : ℤ) ^ 2 := by
  classical
  let bM : Basis (Module.Free.ChooseBasisIndex ℤ M) ℤ M := Module.Free.chooseBasis ℤ M
  let eM := bM.extendOfIsFullLattice ℚ
  let σ := (Module.Free.chooseBasis ℤ L).extendOfIsFullLattice ℚ |>.indexEquiv eM
  let bL : Basis (Module.Free.ChooseBasisIndex ℤ M) ℤ L :=
    (Module.Free.chooseBasis ℤ L).reindex σ
  let eL := bL.extendOfIsFullLattice ℚ
  have hidx : ((L.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup : ℕ) : ℚ)
      = |eM.det eL| :=
    AddSubgroup.relIndex_eq_abs_det _ _ ((Submodule.toAddSubgroup_le _ _).mpr hle) eL eM
      bL.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
      bM.toAddSubgroup_eq_closure_range_extendOfIsFullLattice
  have hmat : (eM.toMatrix eL)ᵀ * LinearMap.BilinForm.toMatrix eM L.form * eM.toMatrix eL
      = LinearMap.BilinForm.toMatrix eL L.form :=
    LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (b := eM) eL L.form
  have hdetL : (L.determinant : ℚ) = Matrix.det (LinearMap.BilinForm.toMatrix eL L.form) := by
    rw [L.determinant_eq_gramDet bL, L.intCast_gramDet bL]
  have hdetM : (M.determinant : ℚ) = Matrix.det (LinearMap.BilinForm.toMatrix eM L.form) := by
    rw [M.determinant_eq_gramDet bM, M.intCast_gramDet bM, hform]
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hdetL, ← hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← hdetM,
    ← Basis.det_apply, hidx]
  rw [sq_abs]
  ring

/-- **The discriminant of a full sublattice scales by the square of the index.** -/
theorem discriminant_eq_mul_relIndex_sq (L M : IntegralLattice V) (hform : L.form = M.form)
    (hle : L.carrier ≤ M.carrier) :
    L.discriminant =
      M.discriminant * (L.carrier.toAddSubgroup.relIndex M.carrier.toAddSubgroup) ^ 2 := by
  rw [discriminant_def, discriminant_def, L.determinant_eq_mul_relIndex_sq M hform hle,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]

private noncomputable def restrictSubmoduleEmb (L : IntegralLattice V) (S : Submodule ℤ L) :
    S →ₗ[ℤ] ℚ ⊗[ℤ] S :=
  (L.restrict S).carrier.subtype.comp (L.restrictCarrierEquiv S).toLinearMap

@[simp]
private theorem restrictSubmoduleEmb_apply (L : IntegralLattice V) (S : Submodule ℤ L) (x : S) :
    L.restrictSubmoduleEmb S x = 1 ⊗ₜ[ℤ] x :=
  L.coe_restrictCarrierEquiv_apply S x

private theorem injective_restrictSubmoduleEmb (L : IntegralLattice V) (S : Submodule ℤ L) :
    Function.Injective (L.restrictSubmoduleEmb S) :=
  Subtype.val_injective.comp (L.restrictCarrierEquiv S).injective

private theorem isFullLattice_map_restrictSubmoduleEmb (L : IntegralLattice V)
    {N S : Submodule ℤ L} (htor : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ N) :
    ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ := by
  let Lsat := L.restrict S
  let Nemb := (N.submoduleOf S).map (L.restrictSubmoduleEmb S)
  have hspan : Submodule.span ℚ (Nemb : Set (ℚ ⊗[ℤ] S)) = ⊤ := by
    rw [eq_top_iff']
    intro x
    obtain ⟨k, hk, hkx⟩ := Submodule.IsLattice.exists_ne_zero_smul_mem ℚ
      Lsat.carrier Submodule.IsFullLattice.span_eq_top x
    obtain ⟨w, hw⟩ := (mem_restrict_carrier_iff _ _ _).mp hkx
    obtain ⟨l, hl, hlw⟩ := htor w.val w.property
    have heq : ((l * k : ℤ) : ℚ) • x =
        L.restrictSubmoduleEmb S ⟨l • w.val, S.smul_mem l w.property⟩ := by
      rw [Int.cast_mul, mul_smul, Int.cast_smul_eq_zsmul ℚ k x, ← hw, Int.cast_smul_eq_zsmul ℚ l]
      simpa only [restrictSubmoduleEmb_apply] using (TensorProduct.tmul_smul l (1 : ℚ) w).symm
    rw [← Submodule.smul_mem_iff (Submodule.span ℚ (Nemb : Set (ℚ ⊗[ℤ] S)))
      ((Int.cast_ne_zero (α := ℚ)).mpr (mul_ne_zero hl hk)), heq]
    exact Submodule.subset_span (Submodule.mem_map_of_mem hlw)
  exact { toIsLattice := Submodule.IsLattice.of_fg ℚ ((_root_.IsNoetherian.noetherian _).map _)
          span_eq_top := hspan }

private noncomputable def restrictSubmoduleEquiv (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) :
    L.restrict N ≃ₗ[ℤ]
      ((L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) :=
  ((L.restrictCarrierEquiv N).symm.trans (Submodule.submoduleOfEquivOfLe hNS).symm).trans
    ((Submodule.equivMapOfInjective (L.restrictSubmoduleEmb S)
        (L.injective_restrictSubmoduleEmb S) (N.submoduleOf S)).trans
      (LinearEquiv.ofEq _ _
        (restrictFull_carrier (L.restrict S) _ hN_le).symm))

private theorem map_restrictFull_submoduleOf_eq (L : IntegralLattice V) {N S : Submodule ℤ L}
    [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) :
    (((L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S))
      hN_le).carrier.submoduleOf (L.restrict S).carrier).map
        (L.restrictCarrierEquiv S).symm.toLinearMap = N.submoduleOf S := by
  rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm, Submodule.submoduleOf,
    ← Submodule.comap_comp, restrictFull_carrier]
  exact Submodule.comap_map_eq_of_injective (L.injective_restrictSubmoduleEmb S) _

private theorem coe_restrictSubmoduleEquiv_apply (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) (z : N) :
    ((L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N z) :
        (L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) :
        ℚ ⊗[ℤ] S) =
      (L.restrictCarrierEquiv S) ⟨z.val, hNS z.property⟩ := by
  -- Rewrite the nested equivalences before simplifying the underlying subtype coercions.
  rw [restrictSubmoduleEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, LinearEquiv.coe_ofEq_apply,
    Submodule.coe_equivMapOfInjective_apply]
  simp only [restrictSubmoduleEmb_apply, coe_restrictCarrierEquiv_apply]

private noncomputable def isometry_restrictSubmoduleEquiv (L : IntegralLattice V)
    {N S : Submodule ℤ L} (hNS : N ≤ S)
    [((N.submoduleOf S).map (L.restrictSubmoduleEmb S)).IsFullLattice ℚ]
    (hN_le : (N.submoduleOf S).map (L.restrictSubmoduleEmb S) ≤ (L.restrict S).carrier) :
    Isometry (L.restrict N)
      ((L.restrict S).restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le) := by
  let Lsat := L.restrict S
  let Lsub := Lsat.restrictFull ((N.submoduleOf S).map (L.restrictSubmoduleEmb S)) hN_le
  refine Isometry.ofCarrierEquiv (L.restrictSubmoduleEquiv hNS hN_le) fun a b ↦ ?_
  obtain ⟨a', rfl⟩ := (L.restrictCarrierEquiv N).surjective a
  obtain ⟨b', rfl⟩ := (L.restrictCarrierEquiv N).surjective b
  apply Int.cast_injective (α := ℚ)
  have h1 := Lsub.integralForm_cast
    (L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N a'))
    (L.restrictSubmoduleEquiv hNS hN_le (L.restrictCarrierEquiv N b'))
  rw [restrictFull_form, L.coe_restrictSubmoduleEquiv_apply hNS hN_le a',
    L.coe_restrictSubmoduleEquiv_apply hNS hN_le b'] at h1
  have h2 := Lsat.integralForm_cast
    (L.restrictCarrierEquiv S ⟨a'.val, hNS a'.property⟩)
    (L.restrictCarrierEquiv S ⟨b'.val, hNS b'.property⟩)
  rw [h1, ← h2, integralForm_restrictCarrierEquiv, integralForm_restrictCarrierEquiv]

/-- For a finite-index sublattice `N ≤ S`, `disc(L.restrict S) * [S : N]² = disc(L.restrict N)`. -/
theorem discriminant_restrict_mul_natCard_quotient_sq (L : IntegralLattice V) {N S : Submodule ℤ L}
    (hNS : N ≤ S) (htor : ∀ s ∈ S, ∃ k : ℤ, k ≠ 0 ∧ k • s ∈ N) :
    (L.restrict S).discriminant * (Nat.card (S ⧸ N.submoduleOf S)) ^ 2 =
      (L.restrict N).discriminant := by
  let Lsat := L.restrict S
  let Nemb := (N.submoduleOf S).map (L.restrictSubmoduleEmb S)
  have hN_le : Nemb ≤ Lsat.carrier := by rintro _ ⟨x, _, rfl⟩; exact Subtype.property _
  have : Nemb.IsFullLattice ℚ := L.isFullLattice_map_restrictSubmoduleEmb htor
  let Lsub := Lsat.restrictFull Nemb hN_le
  have hdisc := Lsub.discriminant_eq_mul_relIndex_sq Lsat (restrictFull_form Lsat Nemb hN_le)
    ((restrictFull_carrier Lsat Nemb hN_le).symm ▸ hN_le)
  have hidx : Lsub.carrier.toAddSubgroup.relIndex Lsat.carrier.toAddSubgroup =
      Nat.card (S ⧸ N.submoduleOf S) := by
    rw [AddSubgroup.relIndex, AddSubgroup.index_eq_card]
    let e_sat := (L.restrictCarrierEquiv S).symm
    have hmap := L.map_restrictFull_submoduleOf_eq hN_le
    exact Nat.card_congr (Submodule.Quotient.equiv _ _ e_sat hmap).toEquiv
  rw [← (L.isometry_restrictSubmoduleEquiv hNS hN_le).discriminant_eq, hidx] at hdisc
  exact hdisc.symm

end IntegralLattice

end TauCeti
