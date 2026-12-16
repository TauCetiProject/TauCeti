/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import TauCeti.LinearAlgebra.IntegralLattice.Gram
public import TauCeti.LinearAlgebra.IntegralLattice.Restriction

import Mathlib.RingTheory.Flat.Basic
import TauCeti.Algebra.Module.Submodule.Saturation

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
* `TauCeti.IntegralLattice.card_torsion_sq_dvd_discriminant_restrict`: the square of the
  order of `(L ⧸ P)_tors` divides the discriminant of `L.restrict P`.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.4.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Matrix Module
open scoped TensorProduct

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

private noncomputable def satSubLattice (L : IntegralLattice V) (P : Submodule ℤ L) :
    Submodule ℤ (ℚ ⊗[ℤ] ↥(Submodule.saturation (nonZeroDivisors ℤ) P)) :=
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  (P.comap sat.subtype).map (TensorProduct.mk ℤ ℚ sat 1)

private theorem isFullLattice_satSubLattice (L : IntegralLattice V) (P : Submodule ℤ L) :
    (satSubLattice L P).IsFullLattice ℚ := by
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  let L_sat := L.restrict sat
  have _ : Module.Finite ℤ L_sat.carrier :=
    Module.Finite.iff_fg.mpr (Submodule.IsLattice.fg ℚ L_sat.carrier)
  have hfg : (satSubLattice L P).FG :=
    (IsNoetherian.noetherian _).map (TensorProduct.mk ℤ ℚ sat 1)
  refine { toIsLattice := Submodule.IsLattice.of_fg ℚ hfg, span_eq_top := top_unique ?_ }
  rw [← L_sat.isFullLattice.span_eq_top, Submodule.span_le]
  intro x hx
  obtain ⟨s, rfl⟩ := (mem_restrict_carrier_iff L sat x).mp hx
  obtain ⟨c, hc, hcs⟩ := Submodule.mem_saturation_iff.mp s.property
  have hcx : (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] s) ∈ satSubLattice L P := by
    refine ⟨(c : ℤ) • s, hcs, ?_⟩
    -- Evaluate the unit tensor map so the tensor scalar-action lemma can rewrite the goal.
    change (1 : ℚ) ⊗ₜ[ℤ] ((c : ℤ) • s) = (c : ℤ) • ((1 : ℚ) ⊗ₜ[ℤ] s)
    rw [TensorProduct.tmul_smul]
  have hmem := (Submodule.span ℚ (satSubLattice L P : Set (ℚ ⊗[ℤ] sat))).smul_mem
    ((c : ℤ) : ℚ)⁻¹ (Submodule.subset_span hcx)
  rwa [← Int.cast_smul_eq_zsmul ℚ, smul_smul,
    inv_mul_cancel₀ (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hc)), one_smul] at hmem

private theorem satSubLattice_le (L : IntegralLattice V) (P : Submodule ℤ L) :
    satSubLattice L P ≤
      (L.restrict (Submodule.saturation (nonZeroDivisors ℤ) P)).carrier := by
  rintro _ ⟨y, _, rfl⟩
  exact (mem_restrict_carrier_iff L _ _).mpr ⟨y, rfl⟩

private theorem discriminant_satSubLattice_eq (L : IntegralLattice V) (P : Submodule ℤ L) :
    let sat := Submodule.saturation (nonZeroDivisors ℤ) P
    let _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
    ((L.restrict sat).restrictFull (satSubLattice L P) (satSubLattice_le L P)).discriminant =
      (L.restrict P).discriminant := by
  intro sat _
  let L_sat := L.restrict sat
  let L_sub := L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)
  have h0_le : P ≤ sat := (Submodule.saturation (nonZeroDivisors ℤ)).le_closure P
  let f : L.restrict P →ₗ[ℤ] L_sub :=
    { toFun x :=
        ⟨1 ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm x), by
          rw [L_sat.restrictFull_carrier]
          exact ⟨Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm x),
            ((L.restrictCarrierEquiv P).symm x).property, rfl⟩⟩
      map_add' _ _ := Subtype.ext (by simp [TensorProduct.tmul_add])
      map_smul' _ _ := Subtype.ext (by simp [TensorProduct.tmul_smul]) }
  have hf_val (w) : (f w : ℚ ⊗[ℤ] sat) =
      (1 : ℚ) ⊗ₜ[ℤ] Submodule.inclusion h0_le ((L.restrictCarrierEquiv P).symm w) := rfl
  have hbij : Function.Bijective f := ⟨fun x y hxy ↦
      (L.restrictCarrierEquiv P).symm.injective (Subtype.ext (congrArg (fun a : sat ↦ (a : L))
        (Module.Flat.tensorProduct_mk_injective ℤ sat ℚ (Subtype.ext_iff.mp hxy)))),
    fun z ↦ by
      have hz : (z : ℚ ⊗[ℤ] sat) ∈ satSubLattice L P := by
        simpa [L_sub, L_sat.restrictFull_carrier] using z.property
      obtain ⟨s, hs, hsz⟩ := hz
      refine ⟨L.restrictCarrierEquiv P ⟨s.val, hs⟩, Subtype.ext ?_⟩
      rw [hf_val, LinearEquiv.symm_apply_apply]; exact hsz⟩
  have hform : ∀ x y : L.restrict P, L_sub.integralForm (f x) (f y) =
      (L.restrict P).integralForm x y := fun x y ↦ by
    obtain ⟨x', rfl⟩ := (L.restrictCarrierEquiv P).surjective x
    obtain ⟨y', rfl⟩ := (L.restrictCarrierEquiv P).surjective y
    have hval (w : P) : L.restrictMap sat (f (L.restrictCarrierEquiv P w) : ℚ ⊗[ℤ] sat) =
        ((w : L) : V) := by
      rw [hf_val, LinearEquiv.symm_apply_apply, restrictMap_tmul, one_smul,
        Submodule.coe_inclusion]
    apply Int.cast_injective (α := ℚ)
    rw [L_sub.integralForm_cast, L_sat.restrictFull_form, ← L.form_restrictMap, hval x', hval y',
      L.integralForm_restrictCarrierEquiv, L.integralForm_cast]
  exact (Isometry.ofCarrierEquiv (LinearEquiv.ofBijective f hbij) hform).discriminant_eq.symm

private theorem relIndex_satSubLattice_eq (L : IntegralLattice V) (P : Submodule ℤ L) :
    let sat := Submodule.saturation (nonZeroDivisors ℤ) P
    let L_sat := L.restrict sat
    let _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
    (L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)).carrier.toAddSubgroup.relIndex
      L_sat.carrier.toAddSubgroup = Nat.card (Submodule.torsion ℤ (L ⧸ P)) := by
  intro sat L_sat _
  let ι₁ : sat →ₗ[ℤ] ℚ ⊗[ℤ] sat := TensorProduct.mk ℤ ℚ sat 1
  have hι₁ : Function.Injective ι₁ := Module.Flat.tensorProduct_mk_injective ℤ sat ℚ
  have hsub : (satSubLattice L P).toAddSubgroup =
      (P.comap sat.subtype).toAddSubgroup.map ι₁.toAddMonoidHom := rfl
  have hcarrier : L_sat.carrier.toAddSubgroup =
      (⊤ : AddSubgroup sat).map ι₁.toAddMonoidHom := by
    ext x
    simp only [L_sat, Submodule.mem_toAddSubgroup, L.mem_restrict_carrier_iff, AddSubgroup.mem_map,
      AddSubgroup.mem_top, true_and]
    rfl
  rw [L_sat.restrictFull_carrier, hsub, hcarrier,
    AddSubgroup.relIndex_map_map_of_injective _ _ hι₁, AddSubgroup.relIndex_top_right,
    AddSubgroup.index_eq_card]
  exact Nat.card_congr (Submodule.saturationQuotEquivTorsion' P (nonZeroDivisors ℤ)).toEquiv

/-- For any submodule `P` of an integral lattice `L`, the square of the order of the torsion
subgroup of `L / P` divides the discriminant of `L.restrict P`. -/
theorem card_torsion_sq_dvd_discriminant_restrict (L : IntegralLattice V) (P : Submodule ℤ L) :
    Nat.card (Submodule.torsion ℤ (L ⧸ P)) ^ 2 ∣ (L.restrict P).discriminant := by
  let sat := Submodule.saturation (nonZeroDivisors ℤ) P
  let L_sat := L.restrict sat
  have _ : (satSubLattice L P).IsFullLattice ℚ := isFullLattice_satSubLattice L P
  let L_sub := L_sat.restrictFull (satSubLattice L P) (satSubLattice_le L P)
  have hmul := L_sub.discriminant_eq_mul_relIndex_sq L_sat (L_sat.restrictFull_form _ _)
    (by rw [L_sat.restrictFull_carrier]; exact satSubLattice_le L P)
  rw [discriminant_satSubLattice_eq L P, relIndex_satSubLattice_eq L P] at hmul
  exact ⟨L_sat.discriminant, hmul.trans (mul_comm _ _)⟩

end IntegralLattice

end TauCeti
