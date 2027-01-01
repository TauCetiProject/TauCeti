/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Exp.NNRealUnits
public import TauCeti.NumberTheory.NumberField.Global.Ideles.PositiveReal
public import TauCeti.NumberTheory.NumberField.Units.Log.Hyperplane

/-!
# The archimedean logarithm of an idele in the sum-zero hyperplane

Let `K` be a number field with `n = [K : ℚ]`, and let `W ⊆ ℝ^{InfinitePlace K}` be the hyperplane
of vectors with coordinate sum zero (`singleParityCheckCode ℝ (InfinitePlace K)`). For an idele `x`
write `‖x_w‖_w` for the normalized absolute value of its component at the infinite place `w`, and
`m_w` for the multiplicity of `w`. This file defines the continuous homomorphism
`ℓ : 𝕀_K → W`,

`ℓ(x)_w = log ‖x_w‖_w - (m_w / n) ∑_v log ‖x_v‖_v`,

the vector of archimedean logarithms projected to `W` along the vector `(m_w)_w`
(`TauCeti.GlobalNumberFields.ideleHyperplaneLog`). It sees only the infinite components. On the
principal idele of a unit `u` of `𝓞 K` it is the logarithmic embedding of `u`, so it carries the
totally positive units at a level onto their logarithmic lattice. It vanishes exactly on the ideles
whose infinite components all have the same ordinary absolute value, for instance on the positive
real ideles `positiveRealIdele K t`. So it is the logarithm that survives in the quotients
`Kˣ \ 𝕀_K / U A_∞⁰` by a level and the positive real scalars.

It has a continuous homomorphic right inverse
(`TauCeti.GlobalNumberFields.ideleHyperplaneExp`), the idele with trivial finite component and the
positive real number `exp(y_w / m_w)` at each infinite place `w`.

## Main declarations

* `TauCeti.GlobalNumberFields.ideleHyperplaneLog`: the map `ℓ`.
* `TauCeti.GlobalNumberFields.ideleHyperplaneLog_unitEmbedding`: on the principal idele of a unit
  it is `TauCeti.unitLogEmbedding`.
* `TauCeti.GlobalNumberFields.ideleHyperplaneLog_eq_zero_iff`: it vanishes exactly when all infinite
  components have the same absolute value.
* `TauCeti.GlobalNumberFields.ideleHyperplaneExp`: the continuous section, with
  `TauCeti.GlobalNumberFields.ideleHyperplaneLog_ideleHyperplaneExp`.

## References

* F. Calegari and D. Geraghty, *Modularity lifting beyond the Taylor–Wiles method*, Invent. Math.
  211 (2018), §8.2, pp. 78–79.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace Module
open scoped NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
/-- The normalized absolute value of a unit of the completion at an infinite place is positive. -/
private theorem completionNormalizedAbsValue_units_pos (w : InfinitePlace K) (a : w.Completionˣ) :
    0 < completionNormalizedAbsValue w a := by
  rw [completionNormalizedAbsValue_apply]
  exact pow_pos (norm_pos_iff.mpr a.ne_zero) _

omit [NumberField K] in
/-- The logarithm of the normalized absolute value at `w` is `m_w` times the logarithm of the
ordinary absolute value. -/
private theorem log_completionNormalizedAbsValue (w : InfinitePlace K) (a : w.Completion) :
    Real.log (completionNormalizedAbsValue w a) = w.mult * Real.log ‖a‖ := by
  rw [completionNormalizedAbsValue_apply, Real.log_pow]

/-- The multiplicities of the infinite places, divided by `[K : ℚ]`, add up to `1`. -/
private theorem sum_mult_div_finrank :
    ∑ w : InfinitePlace K, (w.mult / finrank ℚ K : ℝ) = 1 := by
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_mult_eq, div_self]
  exact_mod_cast finrank_pos.ne'

/-- The projection of a vector on the infinite places to the sum-zero hyperplane along the vector
of multiplicities lies in that hyperplane. -/
private theorem sub_mult_mul_sum_mem (f : InfinitePlace K → ℝ) :
    (fun w ↦ f w - (w.mult / finrank ℚ K : ℝ) * ∑ v, f v) ∈
      singleParityCheckCode ℝ (InfinitePlace K) := by
  rw [mem_singleParityCheckCode, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_mult_div_finrank,
    one_mul, sub_self]

/-- **The archimedean logarithm in the sum-zero hyperplane.** The coordinate of `ℓ(x)` at an
infinite place `w` is `log ‖x_w‖_w - (m_w / [K : ℚ]) ∑_v log ‖x_v‖_v`, where `‖·‖_w` is the
normalized absolute value at `w` and `m_w` the multiplicity of `w`. -/
def ideleHyperplaneLog :
    Additive (IdeleGroup (𝓞 K) K) →+ singleParityCheckCode ℝ (InfinitePlace K) where
  toFun x := ⟨_, sub_mult_mul_sum_mem fun w ↦
    Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord x.toMul))⟩
  map_zero' := by ext w; simp
  map_add' x y := by
    ext w
    have h (v : InfinitePlace K) :
        Real.log (completionNormalizedAbsValue v (v.ideleInfiniteCoord (x.toMul * y.toMul))) =
          Real.log (completionNormalizedAbsValue v (v.ideleInfiniteCoord x.toMul)) +
            Real.log (completionNormalizedAbsValue v (v.ideleInfiniteCoord y.toMul)) := by
      rw [map_mul, Units.val_mul, map_mul, Real.log_mul
        (completionNormalizedAbsValue_units_pos v _).ne'
        (completionNormalizedAbsValue_units_pos v _).ne']
    simp only [toMul_add, Submodule.coe_add, Pi.add_apply, h, Finset.sum_add_distrib]
    ring

/-- The coordinates of `ideleHyperplaneLog`. -/
@[simp]
theorem coe_ideleHyperplaneLog_apply (x : IdeleGroup (𝓞 K) K) (w : InfinitePlace K) :
    (ideleHyperplaneLog (Additive.ofMul x) : InfinitePlace K → ℝ) w =
      Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord x)) -
        (w.mult / finrank ℚ K : ℝ) *
          ∑ v, Real.log (completionNormalizedAbsValue v (v.ideleInfiniteCoord x)) :=
  (rfl)

/-- The archimedean logarithm is continuous. -/
@[fun_prop]
theorem continuous_ideleHyperplaneLog : Continuous (ideleHyperplaneLog (K := K)) := by
  have hlog (w : InfinitePlace K) : Continuous fun x : Additive (IdeleGroup (𝓞 K) K) ↦
      Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord x.toMul)) :=
    ((continuous_completionNormalizedAbsValue w).comp (Units.continuous_val.comp
      ((continuous_ideleInfiniteCoord w).comp continuous_toMul))).log
      fun x ↦ (completionNormalizedAbsValue_units_pos w _).ne'
  refine Continuous.subtype_mk (continuous_pi fun w ↦ ?_) _
  exact (hlog w).sub (continuous_const.mul (continuous_finsetSum _ fun v _ ↦ hlog v))

/-- **The archimedean logarithm of a global unit is its logarithmic embedding.** -/
@[simp]
theorem ideleHyperplaneLog_unitEmbedding (u : (𝓞 K)ˣ) :
    ideleHyperplaneLog (Additive.ofMul (IdeleGroup.unitEmbedding (𝓞 K) K
      (Units.map (algebraMap (𝓞 K) K) u))) = unitLogEmbedding K (Additive.ofMul u) := by
  have h (w : InfinitePlace K) :
      Real.log (completionNormalizedAbsValue w (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding
        (𝓞 K) K (Units.map (algebraMap (𝓞 K) K) u)))) = w.mult * Real.log (w (u : K)) := by
    rw [ideleInfiniteCoord_unitEmbedding]
    simp only [Units.coe_map, MonoidHom.coe_ofClass, RingHom.toMonoidHom_eq_coe,
      completionNormalizedAbsValue_algebraMap, Real.log_pow]
  ext w
  rw [coe_ideleHyperplaneLog_apply, unitLogEmbedding_apply]
  simp only [h, NumberField.Units.sum_mult_mul_log, mul_zero, sub_zero, toMul_ofMul]

/-- **Kernel of the archimedean logarithm.** `ℓ(x) = 0` exactly when all infinite components of `x`
have the same absolute value. -/
theorem ideleHyperplaneLog_eq_zero_iff (x : IdeleGroup (𝓞 K) K) :
    ideleHyperplaneLog (Additive.ofMul x) = 0 ↔
      ∃ c : ℝ, ∀ w : InfinitePlace K, ‖(w.ideleInfiniteCoord x : w.Completion)‖ = c := by
  have hn : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast finrank_pos.ne'
  simp_rw [Subtype.ext_iff, funext_iff, coe_ideleHyperplaneLog_apply,
    log_completionNormalizedAbsValue, ZeroMemClass.coe_zero, Pi.zero_apply, sub_eq_zero]
  constructor
  · intro h
    set S := ∑ v : InfinitePlace K,
      (v.mult : ℝ) * Real.log ‖(v.ideleInfiniteCoord x : v.Completion)‖
    refine ⟨Real.exp (S / finrank ℚ K), fun w ↦ ?_⟩
    have hw : Real.log ‖(w.ideleInfiniteCoord x : w.Completion)‖ = S / finrank ℚ K := by
      have := h w
      field_simp at this ⊢
      linarith
    rw [← hw, Real.exp_log (norm_pos_iff.mpr (w.ideleInfiniteCoord x).ne_zero)]
  · rintro ⟨c, hc⟩ w
    simp only [hc]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_mult_eq]
    field_simp

/-- The archimedean logarithm vanishes on the positive real ideles. -/
@[simp]
theorem ideleHyperplaneLog_positiveRealIdele (t : ℝ≥0ˣ) :
    ideleHyperplaneLog (Additive.ofMul (positiveRealIdele K t)) = 0 :=
  (ideleHyperplaneLog_eq_zero_iff _).mpr ⟨(t : ℝ≥0), fun w ↦ by
    rw [coe_ideleInfiniteCoord, coe_positiveRealIdele_fst, Completion.norm_ofReal,
      NNReal.abs_eq]⟩

/-- **A continuous section of the archimedean logarithm.** For `y` in the sum-zero hyperplane, the
idele with trivial finite component whose component at each infinite place `w` is the positive real
number `exp(y_w / m_w)`, so that its normalized absolute value at `w` is `exp y_w`. -/
def ideleHyperplaneExp :
    Multiplicative (singleParityCheckCode ℝ (InfinitePlace K)) →ₜ* IdeleGroup (𝓞 K) K where
  toFun y := ∏ w, IdeleGroup.ofCompletion (𝓞 K) K w
    (completionNormSection w (NNReal.expUnits (.ofAdd ((y.toAdd : InfinitePlace K → ℝ) w))))
  map_one' := by simp
  map_mul' y z := by
    simp only [toAdd_mul, Submodule.coe_add, Pi.add_apply, ofAdd_add, map_mul,
      Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun w _ ↦
    (IdeleGroup.continuous_ofCompletion _ _ w).comp <| (completionNormSection w).continuous.comp <|
      NNReal.expUnits.continuous.comp <| continuous_ofAdd.comp <|
        (continuous_apply w).comp (continuous_subtypeVal.comp continuous_toAdd)

/-- `ideleHyperplaneExp y` is the product over the infinite places of its components. -/
theorem ideleHyperplaneExp_apply (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) :
    ideleHyperplaneExp y = ∏ w, IdeleGroup.ofCompletion (𝓞 K) K w
      (completionNormSection w (NNReal.expUnits (.ofAdd ((y.toAdd : InfinitePlace K → ℝ) w)))) :=
  (rfl)

/-- The infinite components of `ideleHyperplaneExp y` are the positive real numbers
`exp(y_w / m_w)`. -/
theorem ideleInfiniteCoord_ideleHyperplaneExp
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) (w : InfinitePlace K) :
    w.ideleInfiniteCoord (ideleHyperplaneExp y) =
      completionNormSection w (NNReal.expUnits (.ofAdd ((y.toAdd : InfinitePlace K → ℝ) w))) := by
  classical
  exact (ideleInfiniteCoord_prod_ofCompletion w Finset.univ _).trans (by simp)

/-- The normalized absolute value of the component of `ideleHyperplaneExp y` at `w` is
`exp y_w`. -/
theorem completionNormalizedAbsValue_ideleInfiniteCoord_ideleHyperplaneExp
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) (w : InfinitePlace K) :
    completionNormalizedAbsValue w (w.ideleInfiniteCoord (ideleHyperplaneExp y)) =
      Real.exp ((y.toAdd : InfinitePlace K → ℝ) w) := by
  rw [ideleInfiniteCoord_ideleHyperplaneExp, completionNormalizedAbsValue_completionNormSection,
    NNReal.coe_expUnits, toAdd_ofAdd]

/-- The finite component of `ideleHyperplaneExp y` is trivial. -/
@[simp]
theorem toFiniteIdele_ideleHyperplaneExp
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (ideleHyperplaneExp y) = 1 := by
  simp only [ideleHyperplaneExp_apply, map_prod, IdeleGroup.toFiniteIdele_ofCompletion,
    Finset.prod_const_one]

/-- The components of `ideleHyperplaneExp y` at the real places are positive. -/
theorem extensionEmbeddingOfIsReal_ideleInfiniteCoord_ideleHyperplaneExp_pos
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) {w : InfinitePlace K}
    (hw : w.IsReal) :
    0 < Completion.extensionEmbeddingOfIsReal hw (w.ideleInfiniteCoord (ideleHyperplaneExp y)) := by
  rw [ideleInfiniteCoord_ideleHyperplaneExp, coe_completionNormSection,
    Completion.extensionEmbeddingOfIsReal_ofReal, NNReal.coe_pos]
  exact NNReal.rpow_pos (pos_iff_ne_zero.mpr (Units.ne_zero _))

/-- **`ideleHyperplaneExp` is a right inverse of the archimedean logarithm.** -/
@[simp]
theorem ideleHyperplaneLog_ideleHyperplaneExp
    (y : Multiplicative (singleParityCheckCode ℝ (InfinitePlace K))) :
    ideleHyperplaneLog (Additive.ofMul (ideleHyperplaneExp y)) = y.toAdd := by
  have hsum : ∑ v, (y.toAdd : InfinitePlace K → ℝ) v = 0 :=
    (mem_singleParityCheckCode ℝ (InfinitePlace K)).mp y.toAdd.property
  ext w
  rw [coe_ideleHyperplaneLog_apply]
  simp only [completionNormalizedAbsValue_ideleInfiniteCoord_ideleHyperplaneExp, Real.log_exp, hsum,
    mul_zero, sub_zero]

end TauCeti.GlobalNumberFields
