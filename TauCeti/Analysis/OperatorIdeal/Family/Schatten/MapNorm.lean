/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Invariance
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Projection
import TauCeti.Analysis.RCLike.Basic

/-!
# The `S_p` norm of a linear map on Hilbert–Schmidt operators

For a linear map `T : S₂(E, F) → S₂(E', F')` between Hilbert–Schmidt classes and an exponent
`1 ≤ p ≤ ∞`, the **`S_p` norm** of `T` is

`‖T‖_p = sup { ‖T A‖_p : A ∈ S₂(E, F), ‖A‖_p ≤ 1 } ∈ [0, ∞]`

(`TauCeti.schattenMapNorm`), where `‖·‖_p` is the extended Schatten gauge. It measures `T` on
`S₂ ∩ S_p` with the `S_p` norm on both sides. It may be infinite, and when `p < 2` it may vanish
for a nonzero `T`: a linear map that is zero on `S_p` and not on `S₂` has `‖T‖_p = 0`.

* `‖T A‖_p ≤ ‖T‖_p ‖A‖_p` for `A` of finite `p`-gauge
  (`TauCeti.schattenGauge_apply_le_schattenMapNorm_mul`).
* `‖·‖_p` is a seminorm with values in `[0, ∞]` (`TauCeti.schattenMapNorm_add_le`,
  `TauCeti.schattenMapNorm_smul`, `TauCeti.schattenMapNorm_zero`).
* Composition: `‖S ∘ T‖_p ≤ ‖S‖_p ‖T‖_p`, read in `[0, ∞]` with `0 · ∞ = 0`, unless `‖S‖_p = 0`
  and `‖T‖_p = ∞` (`TauCeti.schattenMapNorm_comp_le`). A bounded operator on `S₂` of norm
  `0` vanishes on the dense finite-rank operators, so it is `0`
  (`TauCeti.eq_zero_of_schattenMapNorm_eq_zero`), and the bound holds with no exception when `S`
  is bounded on `S₂` (`TauCeti.schattenMapNorm_coe_comp_le`).
* For bounded `V : F → F'` and `W : E' → E`, the two-sided multiplication `A ↦ V A W`
  (`TauCeti.SchattenClass.compCompₗ`) has `‖·‖_p ≤ ‖V‖ ‖W‖`
  (`TauCeti.schattenMapNorm_compCompₗ_le`); for isometries `U : F → F'` and `U' : E → E'`, the
  map `A ↦ U A U'†` has `‖·‖_p ≤ 1` (`TauCeti.schattenMapNorm_compCompₗ_adjoint_le`).
* Conjugating `T` by unitary changes of variables `B ↦ U⁻¹ B W` and `A ↦ U' A W'⁻¹` on both
  sides leaves `‖T‖_p` unchanged (`TauCeti.schattenMapNorm_compCompₗ_comp_comp_compCompₗ`).
* A map fixing a nonzero operator of finite `p`-gauge has `‖T‖_p ≥ 1`
  (`TauCeti.one_le_schattenMapNorm_of_apply_eq_self`); so the identity of `S₂(E, F)` for
  nonzero `E` and `F` has `‖id‖_p = 1` (`TauCeti.schattenMapNorm_id`), while on the zero space
  every map has `‖·‖_p = 0` (`TauCeti.schattenMapNorm_of_subsingleton`).
* At `p = 2` the `S_p` norm of a bounded operator on `S₂` is its operator norm
  (`TauCeti.schattenMapNorm_two`).
* For `T` bounded on `S₂` the supremum may be taken over finite-rank operators only
  (`ContinuousLinearMap.schattenMapNorm_eq_iSup_finiteRange`). Boundedness matters: a
  discontinuous linear map on `S₂` can vanish on every finite-rank operator and have `‖T‖_p ≠ 0`.

The completely bounded norm `‖T‖_{cb,p}` is the supremum of this norm over the amplifications
`T^{(m)} : S₂(E^m, F^m) → S₂(E'^m, F'^m)`, `[A_{ij}] ↦ [T A_{ij}]`.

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

theorem schattenMapNorm_def (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p T =
      ⨆ (A : SchattenClass 𝕜 2 E F) (_ : schattenGauge p A.toContinuousLinearMap ≤ 1),
        schattenGauge p (T A).toContinuousLinearMap :=
  (rfl)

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

/-- An element of `S₂` of finite nonzero `p`-gauge `a` has a rescaling `a⁻¹ A` of `p`-gauge `1`. -/
private theorem schattenGauge_smul_inv_toReal {A : SchattenClass 𝕜 2 E F}
    (h₀ : schattenGauge p A.toContinuousLinearMap ≠ 0)
    (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p
        (((schattenGauge p A.toContinuousLinearMap).toReal⁻¹ : 𝕜) • A).toContinuousLinearMap =
      1 := by
  rw [OperatorGauge.Carrier.toContinuousLinearMap_smul, schattenGauge_smul, ← RCLike.ofReal_inv,
    RCLike.eNorm_ofReal_inv_toReal h₀, ENNReal.inv_mul_cancel h₀ hA]

/-- **The defining bound.** `‖T A‖_p ≤ ‖T‖_p ‖A‖_p` for `A` of finite `p`-gauge. -/
theorem schattenGauge_apply_le_schattenMapNorm_mul
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    {A : SchattenClass 𝕜 2 E F} (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    schattenGauge p (T A).toContinuousLinearMap ≤
      schattenMapNorm p T * schattenGauge p A.toContinuousLinearMap := by
  set a := schattenGauge p A.toContinuousLinearMap
  by_cases h₀ : a = 0
  · rw [show A = 0 by simpa [a] using h₀, map_zero,
      OperatorGauge.Carrier.toContinuousLinearMap_zero, (schattenGauge_eq_zero_iff p).2 rfl]
    exact zero_le
  have hle := schattenGauge_apply_le_schattenMapNorm T
    (schattenGauge_smul_inv_toReal (p := p) h₀ hA).le
  rw [map_smul, OperatorGauge.Carrier.toContinuousLinearMap_smul, schattenGauge_smul,
    ← RCLike.ofReal_inv, RCLike.eNorm_ofReal_inv_toReal h₀] at hle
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

/-- A sum of maps of finite `S_p` norm has finite `S_p` norm. -/
theorem schattenMapNorm_add_ne_top {S T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'}
    (hS : schattenMapNorm p S ≠ ∞) (hT : schattenMapNorm p T ≠ ∞) :
    schattenMapNorm p (S + T) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hS, hT⟩) (schattenMapNorm_add_le S T)

/-- `‖c T‖_p = |c| ‖T‖_p`. -/
theorem schattenMapNorm_smul (c : 𝕜) (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (c • T) = ‖c‖ₑ * schattenMapNorm p T := by
  simp only [schattenMapNorm, LinearMap.smul_apply,
    OperatorGauge.Carrier.toContinuousLinearMap_smul, schattenGauge_smul, ENNReal.mul_iSup]

/-- A scalar multiple of a map of finite `S_p` norm has finite `S_p` norm. -/
theorem schattenMapNorm_smul_ne_top (c : 𝕜)
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'} (hT : schattenMapNorm p T ≠ ∞) :
    schattenMapNorm p (c • T) ≠ ∞ := by
  rw [schattenMapNorm_smul]
  exact ENNReal.mul_ne_top eNorm_ne_top hT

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
  · exact (schattenGauge_apply_le_schattenMapNorm_mul S hfin).trans (by gcongr)

/-- A composite of maps of finite `S_p` norm has finite `S_p` norm. -/
theorem schattenMapNorm_comp_ne_top {S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F''}
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F'} (hS : schattenMapNorm p S ≠ ∞)
    (hT : schattenMapNorm p T ≠ ∞) : schattenMapNorm p (S ∘ₗ T) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hS hT) (schattenMapNorm_comp_le S T (.inr hT))

/-- **Lower bound from a fixed vector.** If `T A = A` for some nonzero `A` of finite `p`-gauge,
then `1 ≤ ‖T‖_p`. -/
theorem one_le_schattenMapNorm_of_apply_eq_self
    {T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F} {A : SchattenClass 𝕜 2 E F}
    (hTA : T A = A) (hA₀ : A ≠ 0) (hA : schattenGauge p A.toContinuousLinearMap ≠ ∞) :
    1 ≤ schattenMapNorm p T := by
  have h₀ : schattenGauge p A.toContinuousLinearMap ≠ 0 := by simpa using hA₀
  have h1 := schattenGauge_smul_inv_toReal (p := p) h₀ hA
  set B := ((schattenGauge p A.toContinuousLinearMap).toReal⁻¹ : 𝕜) • A
  have hTB : T B = B := by rw [map_smul, hTA]
  calc (1 : ℝ≥0∞) = schattenGauge p (T B).toContinuousLinearMap := by rw [hTB, h1]
    _ ≤ _ := schattenGauge_apply_le_schattenMapNorm T h1.le

/-- The identity has `‖id‖_p ≤ 1`. -/
theorem schattenMapNorm_id_le :
    schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) ≤ 1 :=
  schattenMapNorm_le fun _ hA ↦ hA

/-- The identity has finite `S_p` norm. -/
theorem schattenMapNorm_id_ne_top :
    schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top schattenMapNorm_id_le

/-- On the zero space every map has `‖T‖_p = 0`. -/
theorem schattenMapNorm_of_subsingleton [Subsingleton (SchattenClass 𝕜 2 E F)]
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p T = 0 := by
  rw [Subsingleton.elim T 0, schattenMapNorm_zero]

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

/-- Two-sided multiplication by bounded operators has finite `S_p` norm. -/
theorem _root_.ContinuousLinearMap.schattenMapNorm_compCompₗ_ne_top (V : F →L[𝕜] F')
    (W : E' →L[𝕜] E) : schattenMapNorm p (SchattenClass.compCompₗ V W) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top)
    (schattenMapNorm_compCompₗ_le V W)

/-- An isometric conjugation `A ↦ U A U'†` has `‖·‖_p ≤ 1`. -/
theorem schattenMapNorm_compCompₗ_adjoint_le (U : F →ₗᵢ[𝕜] F') (U' : E →ₗᵢ[𝕜] E') :
    schattenMapNorm p (SchattenClass.compCompₗ U.toContinuousLinearMap
      (U'.toContinuousLinearMap†) : SchattenClass 𝕜 2 E F →ₗ[𝕜] _) ≤ 1 :=
  schattenMapNorm_le fun A hA ↦ by
    rw [SchattenClass.toContinuousLinearMap_compCompₗ,
      schattenGauge_linearIsometry_comp_comp_adjoint]
    exact hA

/-- **The identity of a nonzero `S₂`** has `‖id‖_p = 1`. -/
@[simp]
theorem schattenMapNorm_id [Nontrivial E] [Nontrivial F] :
    schattenMapNorm p (LinearMap.id : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E F) = 1 := by
  refine le_antisymm schattenMapNorm_id_le ?_
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  have hfin (q : ℝ≥0∞) [Fact (1 ≤ q)] : schattenGauge q (InnerProductSpace.rankOne 𝕜 f e) < ∞ :=
    schattenGauge_lt_top_of_rank_le q (k := 1)
      (by exact_mod_cast InnerProductSpace.rank_rankOne_le f e)
  let A : SchattenClass 𝕜 2 E F :=
    ⟨InnerProductSpace.rankOne 𝕜 f e, OperatorGauge.mem_finiteSubmodule.2 (by simpa using hfin 2)⟩
  exact one_le_schattenMapNorm_of_apply_eq_self (A := A) rfl
    (fun h ↦ by simpa [A, he, hf] using congrArg OperatorGauge.Carrier.toContinuousLinearMap h)
    (hfin p).ne

/-- **The Hilbert–Schmidt endpoint.** At `p = 2` the `S_p` norm of a bounded operator on `S₂` is
its operator norm. -/
@[simp]
theorem schattenMapNorm_two (T : SchattenClass 𝕜 2 E F →L[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm 2 (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') = ‖T‖ₑ := by
  refine le_antisymm (schattenMapNorm_le fun A hA ↦ ?_) (T.opENorm_le_bound fun A ↦ ?_)
  · rw [← SchattenClass.enorm_eq_schattenGauge] at hA ⊢
    exact (T.le_opENorm_of_le hA).trans_eq (mul_one _)
  · have h := schattenGauge_apply_le_schattenMapNorm_mul (p := 2)
      (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') (A := A)
      (by rw [← SchattenClass.enorm_eq_schattenGauge]; exact eNorm_ne_top)
    rwa [← SchattenClass.enorm_eq_schattenGauge, ← SchattenClass.enorm_eq_schattenGauge] at h

/-- **A bounded map of norm zero is zero.** If `T` is bounded on `S₂` and `‖T‖_p = 0`, then
`T = 0`: it vanishes on the finite-rank operators, which are dense in `S₂`. -/
theorem eq_zero_of_schattenMapNorm_eq_zero
    {T : SchattenClass 𝕜 2 E F →L[𝕜] SchattenClass 𝕜 2 E' F'}
    (hT : schattenMapNorm p (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') = 0) :
    T = 0 := by
  refine DFunLike.coe_injective <| T.continuous.ext_on (SchattenClass.dense_setOf_rank_le 2)
    continuous_const fun A ⟨k, hk⟩ ↦ ?_
  have h := schattenGauge_apply_le_schattenMapNorm_mul
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F')
    (schattenGauge_lt_top_of_rank_le p hk).ne
  rw [hT, zero_mul, nonpos_iff_eq_zero, schattenGauge_eq_zero_iff] at h
  exact OperatorGauge.Carrier.toContinuousLinearMap_injective h

/-- **Bounding the norm on finite-rank operators.** If `T` is bounded on `S₂` and `‖T A‖_p ≤ c` for
every finite-rank `A` with `‖A‖_p ≤ 1`, then `‖T‖_p ≤ c`. -/
theorem schattenMapNorm_le_of_finiteRange
    {T : SchattenClass 𝕜 2 E F →L[𝕜] SchattenClass 𝕜 2 E' F'} {c : ℝ≥0∞}
    (h : ∀ A : ContinuousLinearMap.finiteRange 𝕜 E F, schattenGauge p A.val ≤ 1 →
      schattenGauge p (T (finiteRankToSchatten 2 A)).toContinuousLinearMap ≤ c) :
    schattenMapNorm p (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') ≤ c := by
  refine schattenMapNorm_le fun A hA ↦ ?_
  -- `{B | ‖T B‖_p ≤ c}` is closed in `S₂`, since the gauge is lower semicontinuous
  have hcont : Continuous fun B ↦ (T B).toContinuousLinearMap :=
    ((OperatorGauge.Carrier.toContinuousLinearMapL _).comp T).continuous.congr fun B ↦ by simp
  have hclosed : IsClosed {B : SchattenClass 𝕜 2 E F |
      schattenGauge p (T B).toContinuousLinearMap ≤ c} :=
    ((lowerSemicontinuous_schattenGauge p).isClosed_preimage c).preimage hcont
  -- and it contains finite-rank operators arbitrarily close to `A`
  refine hclosed.closure_subset (EMetric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨Y, k, hYk, hY, hYle⟩ := exists_rank_le_schattenGauge_sub_lt 2
    (by simpa using A.gauge_lt_top) hε
  let B : ContinuousLinearMap.finiteRange 𝕜 E F :=
    ⟨Y, (mem_finiteRange_iff_exists_rank_le ..).2 ⟨k, hYk⟩⟩
  refine ⟨finiteRankToSchatten 2 B, h B ((hYle p).trans hA), ?_⟩
  rw [eDist_eq_eNorm_sub, SchattenClass.enorm_eq_schattenGauge]
  simpa [B] using hY

/-- **The `S_p` norm is a supremum over finite-rank operators.** If `T` is bounded on `S₂`, then
`‖T‖_p = sup { ‖T A‖_p : A of finite rank, ‖A‖_p ≤ 1 }`. -/
theorem _root_.ContinuousLinearMap.schattenMapNorm_eq_iSup_finiteRange
    (T : SchattenClass 𝕜 2 E F →L[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') =
      ⨆ (A : ContinuousLinearMap.finiteRange 𝕜 E F) (_ : schattenGauge p A.val ≤ 1),
        schattenGauge p (T (finiteRankToSchatten 2 A)).toContinuousLinearMap :=
  le_antisymm (schattenMapNorm_le_of_finiteRange fun A hA ↦ le_iSup₂_of_le A hA le_rfl)
    (iSup₂_le fun A hA ↦ schattenGauge_apply_le_schattenMapNorm
      (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') (by simpa using hA))

/-- **Composition with a bounded map.** If `S` is bounded on `S₂`, then `‖S ∘ T‖_p ≤ ‖S‖_p ‖T‖_p`
in `[0, ∞]` with no exception. -/
theorem schattenMapNorm_coe_comp_le (S : SchattenClass 𝕜 2 E' F' →L[𝕜] SchattenClass 𝕜 2 E'' F'')
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p ((S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') ∘ₗ T) ≤
      schattenMapNorm p (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') *
        schattenMapNorm p T := by
  by_cases hS : schattenMapNorm p (S : SchattenClass 𝕜 2 E' F' →ₗ[𝕜] SchattenClass 𝕜 2 E'' F'') = 0
  · rw [eq_zero_of_schattenMapNorm_eq_zero hS, ContinuousLinearMap.toLinearMap_zero,
      LinearMap.zero_comp, schattenMapNorm_zero]
    exact zero_le
  · exact schattenMapNorm_comp_le _ _ (.inl hS)

section Unitary

variable {E₁ F₁ E₁' F₁' : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace 𝕜 E₁] [CompleteSpace E₁]
  [NormedAddCommGroup F₁] [InnerProductSpace 𝕜 F₁] [CompleteSpace F₁]
  [NormedAddCommGroup E₁'] [InnerProductSpace 𝕜 E₁'] [CompleteSpace E₁']
  [NormedAddCommGroup F₁'] [InnerProductSpace 𝕜 F₁'] [CompleteSpace F₁']

open SchattenClass in
/-- **Unitary invariance.** Conjugating `T : S₂(E, F) → S₂(E', F')` by the unitary changes of
variables `B ↦ U⁻¹ B W` on `S₂(E₁, F₁)` and `A ↦ U' A W'⁻¹` on `S₂(E', F')`, for linear isometric
equivalences `U : F ≃ F₁`, `W : E ≃ E₁`, `U' : F' ≃ F₁'` and `W' : E' ≃ E₁'`, does not change
its `S_p` norm. -/
theorem schattenMapNorm_compCompₗ_comp_comp_compCompₗ (U : F ≃ₗᵢ[𝕜] F₁) (W : E ≃ₗᵢ[𝕜] E₁)
    (U' : F' ≃ₗᵢ[𝕜] F₁') (W' : E' ≃ₗᵢ[𝕜] E₁')
    (T : SchattenClass 𝕜 2 E F →ₗ[𝕜] SchattenClass 𝕜 2 E' F') :
    schattenMapNorm p (compCompₗ (U' : F' →L[𝕜] F₁') (W'.symm : E₁' →L[𝕜] E') ∘ₗ T ∘ₗ
      compCompₗ (U.symm : F₁ →L[𝕜] F) (W : E →L[𝕜] E₁)) = schattenMapNorm p T := by
  refine le_antisymm (schattenMapNorm_le fun B hB ↦ ?_) (schattenMapNorm_le fun A hA ↦ ?_)
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, toContinuousLinearMap_compCompₗ,
      schattenGauge_linearIsometryEquiv_comp_comp_symm]
    refine schattenGauge_apply_le_schattenMapNorm T ?_
    rwa [toContinuousLinearMap_compCompₗ, ← W.symm_symm,
      schattenGauge_linearIsometryEquiv_comp_comp_symm]
  · set B := compCompₗ (U : F →L[𝕜] F₁) (W.symm : E₁ →L[𝕜] E) A
    have hBA : compCompₗ (U.symm : F₁ →L[𝕜] F) (W : E →L[𝕜] E₁) B = A :=
      OperatorGauge.Carrier.ext <| by ext x; simp [B]
    have hB : schattenGauge p B.toContinuousLinearMap ≤ 1 := by
      rwa [toContinuousLinearMap_compCompₗ, schattenGauge_linearIsometryEquiv_comp_comp_symm]
    have h := schattenGauge_apply_le_schattenMapNorm (compCompₗ (U' : F' →L[𝕜] F₁')
      (W'.symm : E₁' →L[𝕜] E') ∘ₗ T ∘ₗ compCompₗ (U.symm : F₁ →L[𝕜] F) (W : E →L[𝕜] E₁)) hB
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, hBA, toContinuousLinearMap_compCompₗ,
      schattenGauge_linearIsometryEquiv_comp_comp_symm] at h

end Unitary

end TauCeti
