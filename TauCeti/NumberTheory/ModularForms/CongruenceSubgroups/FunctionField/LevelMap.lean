/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.Degree
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.GeneralLinear
import TauCeti.Algebra.GroupWithZero.Divisibility
import TauCeti.FieldTheory.Galois.FixedField

/-!
# The level maps `F_M → F_N` as fixed fields

Let `M ∣ N`. Pulling back along `X(N) → X(M)` embeds the field `F_M` of modular functions of
level `M` with Fourier coefficients in `ℚ(ζ_M)` into `F_N` (`TauCeti.modularFunctionFieldMap`).
This file identifies the image: it is the fixed field in `F_N` of the kernel of the reduction
`GL(2, ℤ/Nℤ) → GL(2, ℤ/Mℤ)`, acting through `TauCeti.modularFunctionFieldGLAction`
(`TauCeti.mem_fieldRange_modularFunctionFieldMap_iff`).

The level map is equivariant: for `γ ∈ GL(2, ℤ/Nℤ)` with reduction `γ_M` modulo `M`, acting by
`γ_M` on `F_M` and then mapping to `F_N` is mapping to `F_N` and then acting by `γ`
(`TauCeti.unop_modularFunctionFieldGLAction_modularFunctionFieldMap`). Writing
`γ = g diag(1, det γ)` with `g ∈ SL(2, ℤ/Nℤ)`, this is checked separately on the fractional linear
part, where pulling back commutes with the action of `SL(2, ℤ)`, and on the diagonal part, where
both sides apply to the Fourier coefficients a field automorphism of `ℂ` sending `ζ_N` to
`ζ_N^(det γ)`, and hence `ζ_M` to `ζ_M^(det γ)`. In particular the kernel of the reduction fixes
the image of `F_M`.

Conversely, let `F ∈ F_N` be fixed by this kernel.

* **Fractional linear part.** `F` is fixed by `Γ(M)`, so it is the pullback of a meromorphic
  function `G` on `X(M)` (`TauCeti.exists_compactifiedQuotientComap_eq_iff_of_dvd`). This is the
  Galois correspondence for the finite Galois extension `ℂ(X(N)) / ℂ(j)`, whose group is the image
  of `SL(2, ℤ/Nℤ)`: an automorphism fixing the pullbacks from `X(M)` comes from some `γ ∈ SL(2, ℤ)`
  acting trivially on the function field of `X(M)`, so `γ ≡ ±1` modulo `M`, and `γ` acts on
  `ℂ(X(N))` as an element of `Γ(M)`.
* **Coefficients.** Every automorphism `σ` of `ℂ` over `ℚ(ζ_M)` sends `ζ_N` to `ζ_N^d` with
  `d ≡ 1` modulo `M`, and acts on the Fourier coefficients of `F` as `diag(1, d)`, an element of
  the kernel. So `F`, and with it `G`, has its Fourier coefficients in `ℚ(ζ_M)`
  (`TauCeti.mem_coeffSubfield_iff_forall_modularFunctionCoeffAction_eq`), that is `G ∈ F_M`.

For `M = 1` the kernel is all of `GL(2, ℤ/Nℤ)`, and the fixed field is the level-one field `ℚ(j)`,
as in `TauCeti.forall_unop_modularFunctionFieldGLAction_apply_eq_iff`.

## Main declarations

* `TauCeti.unop_modularFunctionAction_compactifiedQuotientComap_of_dvd`: pulling back along
  `X(N) → X(M)` commutes with the action of `SL(2, ℤ)`.
* `TauCeti.exists_compactifiedQuotientComap_eq_iff_of_dvd`: the meromorphic functions on `X(N)`
  pulled back from `X(M)` are those fixed by `Γ(M)`.
* `TauCeti.unop_modularFunctionFieldGLAction_modularFunctionFieldMap`: the level map
  `F_M → F_N` is equivariant for the actions of `GL(2, ℤ/Mℤ)` and `GL(2, ℤ/Nℤ)`.
* `TauCeti.mem_fieldRange_modularFunctionFieldMap_iff`: the image of `F_M` in `F_N` is the fixed
  field of the kernel of the reduction `GL(2, ℤ/Nℤ) → GL(2, ℤ/Mℤ)`.

## References

* Goro Shimura, *Introduction to the Arithmetic Theory of Automorphic Functions*, Princeton
  University Press, 1971, Chapter 6.
* D. H. Shin, *Generation of class fields by Siegel–Ramachandra invariants*, §2.
-/

public noncomputable section

open CongruenceSubgroup MulOpposite Subgroup.CompactifiedQuotient TauCeti.RiemannSurface
open Matrix.GeneralLinearGroup (det)
open scoped MatrixGroups

namespace TauCeti

variable {M N : ℕ}

/-! ### Pullbacks from `X(M)` to `X(N)` -/

section Complex

/-- **Pulling back along `X(N) → X(M)` commutes with `SL(2, ℤ)`.** For `M ∣ N` and
`γ ∈ SL(2, ℤ)`, the pullback of `G ∘ γ` is the pullback of `G`, composed with `γ`. -/
@[simp]
theorem unop_modularFunctionAction_compactifiedQuotientComap_of_dvd (h : M ∣ N) (γ : SL(2, ℤ))
    (G : MeromorphicFunction ((Gamma M).map sl2zToPSL2R).CompactifiedQuotient) :
    unop (modularFunctionAction N γ)
        (Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h)) G) =
      Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h))
        (unop (modularFunctionAction M γ) G) := by
  rw [unop_modularFunctionAction, unop_modularFunctionAction]
  exact Subgroup.compactifiedQuotientConjComap_compactifiedQuotientComap _ _ _ _ G

variable [NeZero N]

/-- **The functions on `X(N)` pulled back from `X(M)`.** For `M ∣ N`, a meromorphic function on
`X(N)` is the pullback along `X(N) → X(M)` of a meromorphic function on `X(M)` exactly when it is
fixed by every element of `Γ(M)`. -/
theorem exists_compactifiedQuotientComap_eq_iff_of_dvd (h : M ∣ N)
    {F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient} :
    (∃ G : MeromorphicFunction ((Gamma M).map sl2zToPSL2R).CompactifiedQuotient,
        Subgroup.compactifiedQuotientComap (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h)) G = F) ↔
      ∀ γ ∈ Gamma M, unop (modularFunctionAction N γ) F = F := by
  have : NeZero M := NeZero.of_dvd h
  set φ := Subgroup.compactifiedQuotientComap
    (Subgroup.map_mono (f := sl2zToPSL2R) (Gamma_le_Gamma_of_dvd h))
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨G, rfl⟩ γ hγ
    rw [unop_modularFunctionAction_compactifiedQuotientComap_of_dvd h,
      modularFunctionAction_eq_one_of_mem hγ, unop_one, AlgEquiv.one_apply]
  set H := (modularFunctionActionZMod N).range.unop
  -- The fixed field `ℂ(j)` of `H` consists of pullbacks from `X(1)`, which factor through `X(M)`.
  have hk : IntermediateField.fixedField H ≤ φ.fieldRange := by
    rw [fixedField_unop_range_modularFunctionActionZMod]
    rintro _ ⟨G, rfl⟩
    exact ⟨Subgroup.compactifiedQuotientComap (Gamma M).map_sl2zToPSL2R_le_range_psl2zToPSL2R G,
      (Subgroup.compactifiedQuotientComap_trans _ _ G).symm⟩
  -- By the Galois correspondence for `ℂ(X(N)) / ℂ(j)`, it suffices that every automorphism over
  -- `ℂ(j)` fixing the pullbacks from `X(M)` fixes `F`.
  suffices hF' : F ∈ IntermediateField.extendScalars hk from
    AlgHom.mem_fieldRange.mp ((IntermediateField.mem_extendScalars hk).mp hF')
  rw [← IsGalois.fixedField_fixingSubgroup (IntermediateField.extendScalars hk),
    IntermediateField.mem_fixedField_iff]
  intro σ hσ
  obtain ⟨τ, hτσ⟩ := FixedPoints.toAlgAut_surjective H _ σ
  obtain ⟨g, hg⟩ := Subgroup.mem_unop.mp τ.property
  obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) g
  have hτ (x : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) :
      σ x = unop (modularFunctionAction N γ) x := by
    have hx := DFunLike.congr_fun hτσ x
    rw [MulSemiringAction.toAlgAut_apply, MulSemiringAction.toAlgEquiv_apply] at hx
    -- `σ` is typed over `fixedField H`, `hx` over the defeq `FixedPoints.subfield H _`
    refine hx.symm.trans ?_
    rw [Subgroup.smul_def, AlgEquiv.smul_def, ← modularFunctionActionZMod_map, hg, unop_op]
  -- `γ` acts trivially on the function field of `X(M)`, so `γ ≡ ±1` modulo `M`.
  have hfix (G : MeromorphicFunction ((Gamma M).map sl2zToPSL2R).CompactifiedQuotient) :
      unop (modularFunctionAction M γ) G = G := by
    apply Subgroup.compactifiedQuotientComap_injective (Subgroup.map_mono
      (Gamma_le_Gamma_of_dvd h))
    rw [← unop_modularFunctionAction_compactifiedQuotientComap_of_dvd h, ← hτ]
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ _ ⟨G, rfl⟩
  have hpm := (forall_unop_modularFunctionActionZMod_frickeMeromorphicFunction_eq_iff
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ)).mp fun a _ ↦ by
      rw [modularFunctionActionZMod_map]
      exact hfix _
  rw [hτ]
  rcases hpm with hγ | hγ
  · exact hF γ (Gamma_mem'.mpr hγ)
  · rw [← modularFunctionAction_neg]
    exact hF (-γ) (Gamma_mem'.mpr (by rw [Matrix.SpecialLinearGroup.coe_int_neg, hγ, neg_neg]))

end Complex

/-! ### The arithmetic level maps -/

section Arithmetic

variable [NeZero M] [NeZero N]

/-- **The level map commutes with `SL(2, ℤ/Nℤ)`.** For `M ∣ N` and `g ∈ SL(2, ℤ/Nℤ)` with
reduction `g_M` modulo `M`, the image of `F` in `F_N`, composed with `g`, is the image of
`F ∘ g_M`. -/
@[simp]
theorem unop_modularFunctionFieldActionZMod_modularFunctionFieldMap (h : M ∣ N)
    (g : SL(2, ZMod N)) (F : modularFunctionField M) :
    unop (modularFunctionFieldActionZMod N g) (modularFunctionFieldMap h F) =
      modularFunctionFieldMap h (unop (modularFunctionFieldActionZMod M
        (Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M)) g)) F) := by
  obtain ⟨γ, rfl⟩ := Matrix.SpecialLinearGroup.map_intCast_zmod_surjective (d := N) g
  have hred : Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M))
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) =
      Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod M)) γ := by
    ext i j
    simp
  apply Subtype.ext
  rw [coe_modularFunctionFieldMap_apply, coe_unop_modularFunctionFieldActionZMod_apply,
    coe_unop_modularFunctionFieldActionZMod_apply, coe_modularFunctionFieldMap_apply,
    hred, modularFunctionActionZMod_map, modularFunctionActionZMod_map,
    unop_modularFunctionAction_compactifiedQuotientComap_of_dvd h]

/-- **The level map commutes with `diag(1, d)`.** For `M ∣ N` and a unit `d` modulo `N`, the
image under `diag(1, d)` of the image of `F` in `F_N` is the image of `F` under
`diag(1, d mod M)`, mapped from `F_M` to `F_N`. -/
@[simp]
theorem modularFunctionFieldDiagAction_modularFunctionFieldMap (h : M ∣ N) (d : (ZMod N)ˣ)
    (F : modularFunctionField M) :
    modularFunctionFieldDiagAction N d (modularFunctionFieldMap h F) =
      modularFunctionFieldMap h (modularFunctionFieldDiagAction M (ZMod.unitsMap h d) F) := by
  obtain ⟨σ, hσ⟩ := d.exists_ringEquiv_apply_stdAddChar_one
  have hσM : σ (ZMod.stdAddChar (1 : ZMod M)) =
      ZMod.stdAddChar ((ZMod.unitsMap h d : (ZMod M)ˣ) : ZMod M) := by
    rw [ZMod.unitsMap_val, ← ZMod.castHom_apply]
    exact ZMod.map_stdAddChar_one_of_dvd h hσ
  have hscal : (cuspDatumInftyGamma N).scaling = (cuspDatumInftyGamma M).scaling := by simp
  obtain ⟨k, hk, hw⟩ := TauCeti.Subgroup.CuspDatum.exists_width_eq_nat_mul
    (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h)) _ _ hscal
  lift k to ℕ+ using hk
  apply Subtype.ext
  apply laurentQExpansion_injective (cuspDatumInftyGamma N)
  rw [laurentQExpansion_modularFunctionFieldDiagAction (σ := (σ : ℂ →+* ℂ)) hσ,
    coe_modularFunctionFieldMap_apply, coe_modularFunctionFieldMap_apply,
    laurentQExpansion_compactifiedQuotientComap _ hscal hw,
    laurentQExpansion_compactifiedQuotientComap _ hscal hw,
    laurentQExpansion_modularFunctionFieldDiagAction (σ := (σ : ℂ →+* ℂ)) hσM,
    LaurentSeries.mapRingHom_expand]

/-- **The level map is equivariant.** For `M ∣ N` and `γ ∈ GL(2, ℤ/Nℤ)` with reduction `γ_M`
modulo `M`, the image under `γ` of the image of `F` in `F_N` is the image of `F` under `γ_M`,
mapped from `F_M` to `F_N`. -/
@[simp]
theorem unop_modularFunctionFieldGLAction_modularFunctionFieldMap (h : M ∣ N)
    (γ : GL (Fin 2) (ZMod N)) (F : modularFunctionField M) :
    unop (modularFunctionFieldGLAction N γ) (modularFunctionFieldMap h F) =
      modularFunctionFieldMap h (unop (modularFunctionFieldGLAction M
        (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M)) γ)) F) := by
  have hsl : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M))
      (Matrix.SpecialLinearGroup.toGL γ.slFactor) =
      Matrix.SpecialLinearGroup.toGL
        (Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M)) γ.slFactor) := by
    ext i j
    simp [Matrix.GeneralLinearGroup.map_apply]
  have hdiag : Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M))
      (Matrix.GeneralLinearGroup.diagonal ![1, det γ]) =
      Matrix.GeneralLinearGroup.diagonal ![1, ZMod.unitsMap h (det γ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ZMod.unitsMap_val]
  rw [← Matrix.GeneralLinearGroup.toGL_slFactor_mul_diagGL γ,
    map_mul (Matrix.GeneralLinearGroup.map _), hsl, hdiag, map_mul, map_mul, unop_mul, unop_mul,
    RingAut.mul_apply, RingAut.mul_apply,
    unop_modularFunctionFieldGLAction_diagGL, unop_modularFunctionFieldGLAction_diagGL,
    modularFunctionFieldGLAction_toGL, modularFunctionFieldGLAction_toGL,
    unop_modularFunctionFieldActionZMod_modularFunctionFieldMap,
    modularFunctionFieldDiagAction_modularFunctionFieldMap]

/-- **The image of `F_M` in `F_N` is a fixed field.** For `M ∣ N`, an element of `F_N` lies in
the image of the level map `F_M → F_N` exactly when it is fixed by every `γ ∈ GL(2, ℤ/Nℤ)`
congruent to the identity modulo `M`. -/
theorem mem_fieldRange_modularFunctionFieldMap_iff (h : M ∣ N) {F : modularFunctionField N} :
    F ∈ (modularFunctionFieldMap h).fieldRange ↔
      ∀ γ ∈ (Matrix.GeneralLinearGroup.map (ZMod.castHom h (ZMod M))).ker,
        unop (modularFunctionFieldGLAction N γ) F = F := by
  refine ⟨?_, fun hF ↦ ?_⟩
  · rintro ⟨G, rfl⟩ γ hγ
    rw [unop_modularFunctionFieldGLAction_modularFunctionFieldMap, MonoidHom.mem_ker.mp hγ,
      map_one, unop_one, RingAut.one_apply]
  -- `F` is fixed by `Γ(M)`, so it is the pullback of a function `G` on `X(M)`.
  obtain ⟨G, hG⟩ := (exists_compactifiedQuotientComap_eq_iff_of_dvd h).mpr fun γ hγ ↦ by
    have hγF := hF (Matrix.SpecialLinearGroup.toGL
      (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ)) <| by
        have hγM : Matrix.SpecialLinearGroup.map (ZMod.castHom h (ZMod M))
            (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod N)) γ) = 1 := by
          rw [← Gamma_mem'.mp hγ]
          ext i j
          simp
        rw [MonoidHom.mem_ker, ← Matrix.SpecialLinearGroup.toGL_map, hγM, map_one]
    rw [modularFunctionFieldGLAction_toGL] at hγF
    rw [← modularFunctionActionZMod_map, ← coe_unop_modularFunctionFieldActionZMod_apply, hγF]
  -- The Fourier coefficients of `F` lie in `ℚ(ζ_M)`: an automorphism of `ℂ` over `ℚ(ζ_M)` acts
  -- on them as `diag(1, d)` with `d ≡ 1` modulo `M`.
  have hcoeff : (F : MeromorphicFunction ((Gamma N).map sl2zToPSL2R).CompactifiedQuotient) ∈
      coeffSubfield (cuspDatumInftyGamma N) (Subfield.closure {z : ℂ | z ^ M = 1}) := by
    rw [mem_coeffSubfield_iff_forall_modularFunctionCoeffAction_eq]
    intro σ
    obtain ⟨d, hd⟩ := ZMod.exists_map_stdAddChar_one_eq (N := N) σ
    have hdM : ZMod.castHom h (ZMod M) d = 1 := by
      have hζ : σ (ZMod.stdAddChar (1 : ZMod M)) = ZMod.stdAddChar (1 : ZMod M) :=
        σ.commutes ⟨_, Subfield.subset_closure (ZMod.isPrimitiveRoot_stdAddChar_one M).pow_eq_one⟩
      rw [ZMod.map_stdAddChar_one_of_dvd h hd] at hζ
      exact ZMod.injective_stdAddChar hζ
    have hdF := hF (Matrix.GeneralLinearGroup.diagonal ![1, d]) <| by
      rw [MonoidHom.mem_ker]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hdM]
    rw [unop_modularFunctionFieldGLAction_diagGL] at hdF
    rw [← coe_modularFunctionFieldDiagAction_apply (σ := σ.toRingEquiv) hd, hdF]
  -- Hence `G` has its Fourier coefficients in `ℚ(ζ_M)`, that is `G ∈ F_M`.
  have hGM : G ∈ modularFunctionField M := by
    rw [modularFunctionField_def, ← compactifiedQuotientComap_mem_coeffSubfield_iff
      (Subgroup.map_mono (Gamma_le_Gamma_of_dvd h)) (D := cuspDatumInftyGamma N) (by simp), hG]
    exact hcoeff
  exact ⟨⟨G, hGM⟩, Subtype.ext (by rw [coe_modularFunctionFieldMap_apply, hG])⟩

end Arithmetic

end TauCeti
