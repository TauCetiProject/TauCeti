/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Splitting.Basic
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM

/-!
# Base change of splitting characters

Let `L / E` be an extension of fields with a CM type `Φ` on `E`, and let `Ψ` be the CM type of
`L` induced by `Φ`: the embeddings of `L` whose restriction to `E` lies in `Φ`. A splitting
character `υ` of `E` for `Φ` composed with the norm map of idele classes `N_{L/E} : C_L → C_E` is
the base change `υ ∘ N_{L/E}`, and this file compares it with a splitting character of `L` for
`Ψ`.

The comparison happens at the infinite places. Every place `w` of `L` above a place `v` of `E` is
complex over complex, so `L_w = E_v` and the local norm `N_{L_w/E_v}` is the inverse of the
completion map. Read in the CM coordinates `Φ_v : E_v → ℂ` and `Ψ_w : L_w → ℂ` it is the identity
(`TauCeti.CMType.completionEmbedding_norm_induced`), because `Ψ_w` restricted to `E` is `Φ_v`.
Grouping the places of `L` by the place of `E` below them, the phase `∏_v Φ_v(x_v) / |x_v|` of
`N_{L/E}(x)` is the phase `∏_w Ψ_w(x_w) / |x_w|` of `x` (`TauCeti.CMType.idelePhase_ideleNormMap`).
The norm of an idele whose finite part is a unit of `Ô_L` has finite part a unit of `Ô_E`, so
`υ ∘ N_{L/E}` agrees with the phase for `Ψ` at such ideles. When `L` is a CM field, the norm of
idele classes commutes with complex conjugation
(`TauCeti.GlobalNumberFields.ideleClassNormMap_complexConj_smul`), so conjugation inverts
`υ ∘ N_{L/E}` and the base change is a splitting character of `L` for `Ψ`.

## Main results

* `TauCeti.CMType.completionEmbedding_norm_induced`: in the CM coordinates, the local norm at an
  infinite place is the identity.
* `TauCeti.CMType.idelePhase_ideleNormMap`: the phase of `N_{L/E}(x)` for `Φ` is the phase of `x`
  for the induced CM type.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.baseChange_apply_of_mem_integralUnits`:
  the base change of a splitting character is the induced phase on the ideles with finite part in
  `Ô_L^×`.
* `TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting.baseChange`: for a CM field `L ⊇ E`, the
  base change of a splitting character for `Φ` is a splitting character for the induced CM type.

## Attribution

The statement follows `New.nonempty_splittingChar_of_cmTypeOver` in
`grh/src/Lib/ClassField/Grunwald.lean` of grh-lean (https://github.com/lsernau/grh-lean,
revision `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC), where the splitting character of
the larger field is the composite with the norm.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.IsCMField
open scoped NumberField AdeleGaloisAction
attribute [local instance] AbsoluteValue.Completion.algebraOfLiesOver

namespace TauCeti.CMType

variable {E L : Type*} [Field E] [Field L] [Algebra E L] (Φ : CMType E)

/-- **The local norm at an infinite place, in CM coordinates.** For `w` over `v`, the local norm
`N_{L_w/E_v}` read through `Φ_v` is the coordinate `Ψ_w` of the induced CM type `Ψ`: both places
are complex, so `L_w = E_v`, and `Ψ_w` restricts to `Φ_v` on `E`. -/
theorem completionEmbedding_norm_induced {v : InfinitePlace E} {w : InfinitePlace L}
    [w.LiesOver v] (z : w.Completion) :
    Φ.completionEmbedding v (Algebra.norm v.Completion z) =
      (Φ.induced (algebraMap E L)).completionEmbedding w z := by
  have := nonempty_iff_isTotallyComplex.mp ⟨Φ⟩
  have hw : w.IsUnramified E := isUnramified_iff.mpr (Or.inr (IsTotallyComplex.isComplex _))
  obtain ⟨a, rfl⟩ :=
    (Module.Free.bijective_algebraMap_of_finrank_eq_one (hw.finrank_eq_one v)).surjective z
  rw [Algebra.norm_algebraMap, hw.finrank_eq_one v, pow_one]
  -- `Ψ_w ∘ (E_v → L_w)` is a continuous extension of `Φ_v`, hence `Φ.completionEmbedding v`
  have h := Φ.eq_completionEmbedding (w := v)
    (f := ((Φ.induced (algebraMap E L)).completionEmbedding w).comp
      (algebraMap v.Completion w.Completion))
    ((continuous_completionEmbedding _ w).comp (continuous_algebraMap _ _)) fun x ↦ by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E L w.Completion, completionEmbedding_algebraMap,
        ← RingHom.comp_apply, embedding_induced_comp, LiesOver.comap_eq w v]
  exact (DFunLike.congr_fun h a).symm

variable [NumberField E] [NumberField L]

open TauCeti.GlobalNumberFields

/-- The phase factor of `N_{L/E}(x)` at an infinite place `v` of `E` is the product of the phase
factors of `x` for the induced CM type at the places above `v`. -/
private theorem phase_ideleInfiniteCoord_ideleNormMap (v : InfinitePlace E)
    [Fintype {w : InfinitePlace L // w.LiesOver v}] (x : IdeleGroup (𝓞 L) L) :
    Φ.completionEmbedding v (v.ideleInfiniteCoord (ideleNormMap E L x)) /
        ‖(v.ideleInfiniteCoord (ideleNormMap E L x) : v.Completion)‖ =
      ∏ w : {w : InfinitePlace L // w.LiesOver v},
        (Φ.induced (algebraMap E L)).completionEmbedding w.val (w.val.ideleInfiniteCoord x) /
          ‖(w.val.ideleInfiniteCoord x : w.val.Completion)‖ := by
  rw [ideleInfiniteCoord_ideleNormMap, finprod_eq_prod_of_fintype, Units.coe_prod, map_prod,
    norm_prod, Complex.ofReal_prod, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have := w.property
  rw [Algebra.coe_normUnits, ← Φ.norm_completionEmbedding v, completionEmbedding_norm_induced,
    norm_completionEmbedding]

/-- **The phase of a norm.** The phase `∏_v Φ_v(y_v) / |y_v|` of the norm `y = N_{L/E}(x)` is the
phase `∏_w Ψ_w(x_w) / |x_w|` of `x` for the CM type `Ψ` of `L` induced by `Φ`. -/
theorem idelePhase_ideleNormMap (x : IdeleGroup (𝓞 L) L) :
    Φ.idelePhase (ideleNormMap E L x) = (Φ.induced (algebraMap E L)).idelePhase x := by
  classical
  ext
  rw [coe_idelePhase_apply, coe_idelePhase_apply,
    ← Fintype.prod_fiberwise (fun w : InfinitePlace L ↦ w.comap (algebraMap E L))]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [phase_ideleInfiniteCoord_ideleNormMap]
  let e : {w : InfinitePlace L // w.comap (algebraMap E L) = v} ≃
      {w : InfinitePlace L // w.LiesOver v} := Equiv.subtypeEquivRight fun w ↦
    ⟨fun hw ↦ hw ▸ inferInstance, fun _ ↦ LiesOver.comap_eq w v⟩
  exact (Fintype.prod_equiv e _ _ fun _ ↦ rfl).symm

end TauCeti.CMType

namespace TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting

variable {E L : Type*} [Field E] [NumberField E] [IsCMField E] [Field L] [NumberField L]
  [Algebra E L] {Φ : CMType E} {υ : HeckeCharacter E}

/-- **The base change of a splitting character on the integral ideles.** At an idele `x` of `L`
whose finite part is a unit of `Ô_L`, `υ(N_{L/E}(x))` is the phase `∏_w Ψ_w(x_w) / |x_w|` of `x`
for the CM type `Ψ` of `L` induced by `Φ`. -/
theorem baseChange_apply_of_mem_integralUnits (hυ : υ.IsSplitting Φ) (x : IdeleGroup (𝓞 L) L)
    (hx : IdeleGroup.toFiniteIdele (𝓞 L) L x ∈ FiniteAdeleRing.integralUnits (𝓞 L) L) :
    (baseChange L υ x : ℂ) = (Φ.induced (algebraMap E L)).idelePhase x := by
  rw [baseChange_apply, ideleClassNormMap_mk,
    hυ.apply_of_mem_integralUnits _ (toFiniteIdele_ideleNormMap_mem_integralUnits hx),
    CMType.idelePhase_ideleNormMap]

/-- **Base change of splitting characters along a CM extension.** For a splitting character `υ`
of `E` for `Φ` and a CM field `L ⊇ E`, the composite `υ ∘ N_{L/E}` is a splitting character of `L`
for the CM type induced by `Φ`. -/
theorem baseChange [IsCMField L] (hυ : υ.IsSplitting Φ) :
    (baseChange L υ).IsSplitting (Φ.induced (algebraMap E L)) where
  norm_apply c := by rw [baseChange_apply]; exact hυ.norm_apply _
  apply_conj c := by
    rw [baseChange_apply, baseChange_apply, ideleClassNormMap_complexConj_smul, hυ.apply_conj]
  apply_of_mem_integralUnits := hυ.baseChange_apply_of_mem_integralUnits

end TauCeti.GlobalNumberFields.HeckeCharacter.IsSplitting
