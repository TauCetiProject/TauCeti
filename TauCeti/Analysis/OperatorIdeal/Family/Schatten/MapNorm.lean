/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection

/-!
# The `S_p` norm of a linear map on Hilbert–Schmidt operators

For a linear map `T : S₂(E, F) → S₂(E', F')` between Hilbert–Schmidt classes and an exponent
`1 ≤ p ≤ ∞`, the **`S_p` norm** of `T` is

`‖T‖_p = sup { ‖T A‖_p : A ∈ S₂(E, F), ‖A‖_p ≤ 1 } ∈ [0, ∞]`

(`TauCeti.schattenMapNorm`), where `‖·‖_p` is the extended Schatten gauge. It measures `T` on
`S₂ ∩ S_p` with the `S_p` norm on both sides. It may be infinite, and when `p < 2` it may vanish
for a nonzero `T`: a linear map that is zero on `S_p` and not on `S₂` has `‖T‖_p = 0`.

* `‖T A‖_p ≤ ‖T‖_p ‖A‖_p` for `A` of finite `p`-gauge (`TauCeti.schattenGauge_apply_le_mul`).
* `‖·‖_p` is a seminorm with values in `[0, ∞]` (`TauCeti.schattenMapNorm_add_le`,
  `TauCeti.schattenMapNorm_smul`, `TauCeti.schattenMapNorm_zero`).
* Composition: `‖S ∘ T‖_p ≤ ‖S‖_p ‖T‖_p`, read in `[0, ∞]` with `0 · ∞ = 0`, unless `‖S‖_p = 0`
  and `‖T‖_p = ∞` (`TauCeti.schattenMapNorm_comp_le`).
* For bounded `V : F → F'` and `W : E' → E`, the map `A ↦ V A W`
  (`TauCeti.SchattenClass.compCompₗ`) has `‖·‖_p ≤ ‖V‖ ‖W‖`
  (`TauCeti.schattenMapNorm_compCompₗ_le`); for isometries `U : F → F'` and `U' : E → E'`, the
  map `A ↦ U A U'†` is isometric for every `p` (`TauCeti.schattenGauge_compCompₗ_adjoint`), with
  the contraction `B ↦ U† B U'` as a left inverse (`TauCeti.SchattenClass.compCompₗ_adjoint_comp`).
* A map fixing a nonzero operator of finite `p`-gauge has `‖T‖_p ≥ 1`
  (`TauCeti.one_le_schattenMapNorm_of_apply_eq_self`); so the identity of `S₂(E, E)` for a
  nonzero `E` has `‖id‖_p = 1` (`TauCeti.schattenMapNorm_id`), while on the zero space every map
  has `‖·‖_p = 0` (`TauCeti.schattenMapNorm_of_subsingleton`).

The completely bounded norm `‖T‖_{cb,p}` is the supremum of this norm over the amplifications
`T^{(m)} : S₂(E^m) → S₂(F^m)`, `[A_{ij}] ↦ [T A_{ij}]`.

## References

* V. Lafforgue, M. de la Salle, *Non commutative Lp spaces without the completely bounded
  approximation property*, Duke Math. J. 160 (2011); arXiv 1004.2327v3, equation (2).
-/

public section

noncomputable section

open ContinuousLinearMap
open scoped ENNReal InnerProduct NNReal

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {E F E' F' E'' F'' : Type*}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] [CompleteSpace E']
  [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [CompleteSpace F']
  [NormedAddCommGroup E''] [InnerProductSpace 𝕜 E''] [CompleteSpace E'']
  [NormedAddCommGroup F''] [InnerProductSpace 𝕜 F''] [CompleteSpace F'']

/-- The **`S_p` norm** `‖T‖_p ∈ [0, ∞]` of a linear map `T : S₂(E, F) → S₂(E', F')`: the
supremum of `‖T A‖_p` over Hilbert–Schmidt operators `A` with `‖A‖_p ≤ 1`. -/
def schattenMapNorm (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') : ℝ≥0∞ :=
  ⨆ (A : SchattenClass 𝕜 2 E F) (_ : schattenGauge p A.toContinuousLinearMap ≤ 1),
    schattenGauge p (T A).toContinuousLinearMap

variable {p}

theorem schattenGauge_apply_le_schattenMapNorm
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') {A : SchattenClass 𝕜 2 E F}
    (hA : schattenGauge p A.toContinuousLinearMap ≤ 1) :
    schattenGauge p (T A).toContinuousLinearMap ≤ schattenMapNorm p T :=
  le_iSup₂ (f := fun (A : SchattenClass 𝕜 2 E F) (_ : schattenGauge p A.toContinuousLinearMap ≤ 1)
    ↦ schattenGauge p (T A).toContinuousLinearMap) A hA

theorem schattenMapNorm_le {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'} {c : ℝ≥0∞}
    (h : ∀ A : SchattenClass 𝕜 2 E F, schattenGauge p A.toContinuousLinearMap ≤ 1 →
      schattenGauge p (T A).toContinuousLinearMap ≤ c) :
    schattenMapNorm p T ≤ c :=
  iSup₂_le h

/-- The extended Schatten gauge vanishes only at `0`. -/
theorem schattenGauge_eq_zero_iff {X : E →L[𝕜] F} :
    schattenGauge p X = 0 ↔ X = 0 := by
  rw [← schattenOperatorGauge_apply, OperatorGauge.map_eq_zero_iff]

/-- The Schatten gauge of a scalar multiple of an element of `S₂`. -/
theorem schattenGauge_smul_toContinuousLinearMap (c : 𝕜) (A : SchattenClass 𝕜 2 E F) :
    schattenGauge p (c • A).toContinuousLinearMap =
      ‖c‖ₑ * schattenGauge p A.toContinuousLinearMap := by
  rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, schattenGauge_smul]

/-- An element of `S₂` of finite nonzero `p`-gauge `a` has a rescaling `a⁻¹ A` of `p`-gauge `1`. -/
private theorem schattenGauge_smul_inv_toReal {A : SchattenClass 𝕜 2 E F}
    (h₀ : schattenGauge p A.toContinuousLinearMap ≠ 0)
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p
        (((schattenGauge p A.toContinuousLinearMap).toReal⁻¹ : 𝕜) • A).toContinuousLinearMap =
      1 := by
  rw [schattenGauge_smul_toContinuousLinearMap, ← RCLike.ofReal_inv, ← ofReal_norm,
    RCLike.norm_ofReal, abs_inv, abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_inv_of_pos
      (ENNReal.toReal_pos h₀ hA), ENNReal.ofReal_toReal hA, ENNReal.inv_mul_cancel h₀ hA]

/-- **The defining bound.** `‖T A‖_p ≤ ‖T‖_p ‖A‖_p` for `A` of finite `p`-gauge. -/
theorem schattenGauge_apply_le_mul (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    {A : SchattenClass 𝕜 2 E F} (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (T A).toContinuousLinearMap ≤
      schattenMapNorm p T * schattenGauge p A.toContinuousLinearMap := by
  set a := schattenGauge p A.toContinuousLinearMap
  by_cases h₀ : a = 0
  · have : A = 0 := OperatorGauge.Carrier.toContinuousLinearMap_injective
      (schattenGauge_eq_zero_iff.1 h₀)
    rw [this, map_zero, OperatorGauge.Carrier.toContinuousLinearMap_zero,
      schattenGauge_eq_zero_iff.2 rfl]
    exact zero_le
  have hle := schattenGauge_apply_le_schattenMapNorm T
    (schattenGauge_smul_inv_toReal (p := p) h₀ hA).le
  rw [map_smul, schattenGauge_smul_toContinuousLinearMap, ← RCLike.ofReal_inv, ← ofReal_norm,
    RCLike.norm_ofReal, abs_inv, abs_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos h₀ hA), ENNReal.ofReal_toReal hA] at hle
  calc schattenGauge p (T A).toContinuousLinearMap
      = a * (a⁻¹ * schattenGauge p (T A).toContinuousLinearMap) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel h₀ hA, one_mul]
    _ ≤ a * schattenMapNorm p T := by gcongr
    _ = _ := mul_comm _ _

@[simp]
theorem schattenMapNorm_zero :
    schattenMapNorm p (0 : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') = 0 :=
  nonpos_iff_eq_zero.1 <| schattenMapNorm_le fun A _ ↦ by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_zero, schattenGauge_eq_zero_iff]

/-- `‖S + T‖_p ≤ ‖S‖_p + ‖T‖_p`. -/
theorem schattenMapNorm_add_le (S T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (S + T) ≤ schattenMapNorm p S + schattenMapNorm p T :=
  schattenMapNorm_le fun A hA ↦ by
    rw [LinearMap.add_apply, OperatorGauge.Carrier.toContinuousLinearMap_add]
    exact (schattenGauge_add_le p _ _).trans (add_le_add
      (schattenGauge_apply_le_schattenMapNorm S hA) (schattenGauge_apply_le_schattenMapNorm T hA))

/-- `‖c T‖_p = |c| ‖T‖_p`. -/
theorem schattenMapNorm_smul (c : 𝕜) (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (c • T) = ‖c‖ₑ * schattenMapNorm p T := by
  simp only [schattenMapNorm, LinearMap.smul_apply, schattenGauge_smul_toContinuousLinearMap,
    ENNReal.mul_iSup]

/-- **Composition.** `‖S ∘ T‖_p ≤ ‖S‖_p ‖T‖_p` in `[0, ∞]`, unless `‖S‖_p = 0` and
`‖T‖_p = ∞`. -/
theorem schattenMapNorm_comp_le (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'')
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    (h : schattenMapNorm p S ≠ 0 ∨ schattenMapNorm p T ≠ ∞) :
    schattenMapNorm p (S ∘ₗ T) ≤ schattenMapNorm p S * schattenMapNorm p T := by
  refine schattenMapNorm_le fun A hA ↦ ?_
  have hTA := schattenGauge_apply_le_schattenMapNorm T hA
  rw [LinearMap.comp_apply]
  by_cases hfin : schattenGauge p (T A).toContinuousLinearMap = ∞
  · have hT : schattenMapNorm p T = ∞ := top_le_iff.1 (hfin ▸ hTA)
    rw [hT, ENNReal.mul_top (h.resolve_right (not_not.2 hT))]
    exact le_top
  · exact (schattenGauge_apply_le_mul S hfin).trans (by gcongr)

/-- **Lower bound from a fixed vector.** If `T A = A` for some nonzero `A` of finite `p`-gauge,
then `1 ≤ ‖T‖_p`. -/
theorem one_le_schattenMapNorm_of_apply_eq_self
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F} {A : SchattenClass 𝕜 2 E F}
    (hTA : T A = A) (hA₀ : A ≠ 0) (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    1 ≤ schattenMapNorm p T := by
  have h₀ : schattenGauge p A.toContinuousLinearMap ≠ 0 := fun h ↦ hA₀
    (OperatorGauge.Carrier.toContinuousLinearMap_injective (schattenGauge_eq_zero_iff.1 h))
  have h1 := schattenGauge_smul_inv_toReal (p := p) h₀ hA
  set B := ((schattenGauge p A.toContinuousLinearMap).toReal⁻¹ : 𝕜) • A
  have hTB : T B = B := by rw [map_smul, hTA]
  calc (1 : ℝ≥0∞) = schattenGauge p (T B).toContinuousLinearMap := by rw [hTB, h1]
    _ ≤ _ := schattenGauge_apply_le_schattenMapNorm T h1.le

/-- The identity has `‖id‖_p ≤ 1`. -/
theorem schattenMapNorm_id_le :
    schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) ≤ 1 :=
  schattenMapNorm_le fun _ hA ↦ hA

/-- On the zero space every map has `‖T‖_p = 0`. -/
theorem schattenMapNorm_of_subsingleton [Subsingleton (SchattenClass 𝕜 2 E F)]
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p T = 0 := by
  rw [Subsingleton.elim T 0, schattenMapNorm_zero]

/-! ### Two-sided multiplication -/

namespace SchattenClass

/-- Two-sided multiplication `A ↦ V A W : S₂(E, F) → S₂(E', F')` by bounded operators
`V : F → F'` and `W : E' → E`. -/
def compCompₗ (V : F →L[𝕜] F') (W : E' →L[𝕜] E) :
    SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F' where
  toFun A := ⟨V ∘L A.toContinuousLinearMap ∘L W,
    comp_comp_mem_finiteSubmodule_schattenOperatorGauge 2 V A.mem_finiteSubmodule W⟩
  map_add' A B := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_add, comp_add, add_comp]
  map_smul' c A := OperatorGauge.Carrier.ext <| by
    simp [OperatorGauge.Carrier.toContinuousLinearMap_smul]

@[simp]
theorem toContinuousLinearMap_compCompₗ (V : F →L[𝕜] F') (W : E' →L[𝕜] E)
    (A : SchattenClass 𝕜 2 E F) :
    (compCompₗ V W A).toContinuousLinearMap = V ∘L A.toContinuousLinearMap ∘L W :=
  (rfl)

/-- For isometries `U : F → F'` and `U' : E → E'`, `B ↦ U† B U'` is a left inverse of
`A ↦ U A U'†`. -/
theorem compCompₗ_adjoint_comp (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E') (A : SchattenClass 𝕜 2 E F) :
    compCompₗ (U.toContinuousLinearMap†) U'.toContinuousLinearMap
        (compCompₗ U.toContinuousLinearMap (U'.toContinuousLinearMap†) A) = A := by
  have hU := (norm_map_iff_adjoint_comp_self U.toContinuousLinearMap).1 U.norm_map
  have hU' := (norm_map_iff_adjoint_comp_self U'.toContinuousLinearMap).1 U'.norm_map
  refine OperatorGauge.Carrier.ext ?_
  simp only [toContinuousLinearMap_compCompₗ, ← comp_assoc, hU]
  simp [comp_assoc, hU', one_def]

end SchattenClass

/-- **Two-sided multiplication.** `A ↦ V A W` has `‖·‖_p ≤ ‖V‖ ‖W‖`. -/
theorem schattenMapNorm_compCompₗ_le (V : F →L[𝕜] F') (W : E' →L[𝕜] E) :
    schattenMapNorm p (SchattenClass.compCompₗ V W) ≤ ‖V‖ₑ * ‖W‖ₑ :=
  schattenMapNorm_le fun A hA ↦ by
    rw [SchattenClass.toContinuousLinearMap_compCompₗ]
    calc schattenGauge p (V ∘L A.toContinuousLinearMap ∘L W)
        ≤ ‖V‖ₑ * schattenGauge p A.toContinuousLinearMap * ‖W‖ₑ :=
          schattenGauge_comp_comp_le p V _ W
      _ ≤ ‖V‖ₑ * 1 * ‖W‖ₑ := by gcongr
      _ = _ := by rw [mul_one]

/-- **Isometric conjugation.** For isometries `U : F → F'` and `U' : E → E'`, the map
`A ↦ U A U'†` preserves every `p`-gauge. -/
theorem schattenGauge_compCompₗ_adjoint (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E')
    (A : SchattenClass 𝕜 2 E F) :
    schattenGauge p (SchattenClass.compCompₗ U.toContinuousLinearMap
      (U'.toContinuousLinearMap†) A).toContinuousLinearMap =
      schattenGauge p A.toContinuousLinearMap :=
  schattenGauge_linearIsometry_comp_comp_adjoint p U A.toContinuousLinearMap U'

/-- An isometric conjugation `A ↦ U A U'†` has `‖·‖_p ≤ 1`. -/
theorem schattenMapNorm_compCompₗ_adjoint_le (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E') :
    schattenMapNorm p (SchattenClass.compCompₗ U.toContinuousLinearMap
      (U'.toContinuousLinearMap†) : SchattenClass 𝕜 2 E F →ₗ[𝕜] _) ≤ 1 :=
  schattenMapNorm_le fun A hA ↦ (schattenGauge_compCompₗ_adjoint U U' A).trans_le hA

/-- **The identity of a nonzero `S₂`** has `‖id‖_p = 1`. -/
theorem schattenMapNorm_id [Nontrivial E] :
    schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E E →ₗ[𝕜] SchattenClass 𝕜 2 E E) = 1 := by
  refine le_antisymm schattenMapNorm_id_le ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  have hU : Module.finrank 𝕜 (𝕜 ∙ e) = 1 := finrank_span_singleton he
  let A : SchattenClass 𝕜 2 E E := ⟨(𝕜 ∙ e).starProjection, by
    rw [OperatorGauge.mem_finiteSubmodule, schattenOperatorGauge_apply,
      schattenGauge_starProjection_of_finrank_eq_one 2 _ hU]
    exact ENNReal.one_lt_top⟩
  have hA : schattenGauge p A.toContinuousLinearMap = 1 :=
    schattenGauge_starProjection_of_finrank_eq_one p _ hU
  refine one_le_schattenMapNorm_of_apply_eq_self (A := A) rfl (fun h ↦ ?_) (by simp [hA])
  have : schattenGauge p A.toContinuousLinearMap = 0 := by
    rw [h, OperatorGauge.Carrier.toContinuousLinearMap_zero, schattenGauge_eq_zero_iff]
  simp [hA] at this

end TauCeti
