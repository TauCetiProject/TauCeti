/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.InfinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.InfinitePlace.Completion.Real

/-!
# The positive real ideles

Let `K` be a number field. A positive real number `t` defines the idele whose component is `t` at
every infinite place and `1` at every finite place. This gives a continuous injective homomorphism
`ℝ_{>0} → 𝔸_Kˣ` (`TauCeti.GlobalNumberFields.positiveRealIdele`), the diagonal embedding of the
positive real numbers at the archimedean places. The idele norm of the image of `t` is
`t ^ [K : ℚ]`.

The image is the identity component of the real points of the largest `ℚ`-split torus of
`Res_{K/ℚ} 𝔾ₘ`. When `K` has more than one infinite place it is smaller than the group of ideles
with positive real components at the infinite places and trivial finite component.

## Main declarations

* `TauCeti.GlobalNumberFields.positiveRealIdele`: the homomorphism `ℝ≥0ˣ →* 𝔸_Kˣ`.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_positiveRealIdele`: the idele norm of its values.
* `TauCeti.GlobalNumberFields.positiveRealIdeleNormSection`: the continuous section
  `t ↦ t ^ (1 / [K : ℚ])` of the idele norm on the positive real ideles.

## References

* J. Arthur, *An introduction to the trace formula*, Clay Math. Proc. 4 (2005), §3, pp. 15-16.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace
open scoped NNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- The idele with component `t` at every infinite place and `1` at every finite place, as a
homomorphism from the group of positive real numbers. -/
def positiveRealIdele : ℝ≥0ˣ →* IdeleGroup (𝓞 K) K :=
  (IdeleGroup.ofInfiniteIdele (𝓞 K) K).comp <| Units.map
    ((infiniteAdeleOfReal K).comp NNReal.toRealHom).toMonoidHom

variable {K}

omit [NumberField K] in
/-- The infinite idele behind `positiveRealIdele K t` has all components `t`. -/
private theorem units_map_infiniteAdeleOfReal_apply (t : ℝ≥0ˣ) (w : InfinitePlace K) :
    (Units.map ((infiniteAdeleOfReal K).comp NNReal.toRealHom).toMonoidHom t :
      InfiniteAdeleRing K) w = Completion.ofReal w (t : ℝ≥0) := by
  simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.comp_apply,
    NNReal.coe_toRealHom, infiniteAdeleOfReal_apply]

/-- The underlying adele of `positiveRealIdele K t`. -/
theorem coe_positiveRealIdele (t : ℝ≥0ˣ) :
    (positiveRealIdele K t : AdeleRing (𝓞 K) K) =
      ((fun w ↦ Completion.ofReal w (t : ℝ≥0) : InfiniteAdeleRing K), 1) := by
  rw [positiveRealIdele, MonoidHom.comp_apply, IdeleGroup.coe_ofInfiniteIdele]
  exact congrArg (·, 1) (funext (units_map_infiniteAdeleOfReal_apply t))

/-- The component of `positiveRealIdele K t` at an infinite place is `t`. -/
@[simp]
theorem coe_positiveRealIdele_fst (t : ℝ≥0ˣ) (w : InfinitePlace K) :
    (positiveRealIdele K t : AdeleRing (𝓞 K) K).1 w = Completion.ofReal w (t : ℝ≥0) :=
  congr($(coe_positiveRealIdele t).1 w)

/-- The finite component of `positiveRealIdele K t` is trivial. -/
@[simp]
theorem coe_positiveRealIdele_snd (t : ℝ≥0ˣ) :
    (positiveRealIdele K t : AdeleRing (𝓞 K) K).2 = 1 :=
  congr($(coe_positiveRealIdele t).2)

/-- The finite idele underlying `positiveRealIdele K t` is trivial. -/
@[simp]
theorem toFiniteIdele_positiveRealIdele (t : ℝ≥0ˣ) :
    IdeleGroup.toFiniteIdele (𝓞 K) K (positiveRealIdele K t) = 1 :=
  Units.ext (by rw [IdeleGroup.coe_toFiniteIdele, coe_positiveRealIdele_snd, Units.val_one])

/-- The idele norm of `positiveRealIdele K t` is `t ^ [K : ℚ]`. -/
@[simp]
theorem coe_ideleNorm_positiveRealIdele (t : ℝ≥0ˣ) :
    ((ideleNorm (positiveRealIdele K t) : ℝ≥0) : ℝ) = (t : ℝ≥0) ^ Module.finrank ℚ K := by
  rw [positiveRealIdele, MonoidHom.comp_apply, coe_ideleNorm_ofInfiniteIdele, ← sum_mult_eq,
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [units_map_infiniteAdeleOfReal_apply, completionNormalizedAbsValue_ofReal,
    abs_of_nonneg (NNReal.coe_nonneg _)]

variable (K)

/-- The homomorphism from the positive real numbers to the ideles is injective. -/
theorem positiveRealIdele_injective : Function.Injective (positiveRealIdele K) := fun s t h ↦ by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  refine Units.ext (NNReal.coe_injective ((Completion.ofReal w).injective ?_))
  rw [← coe_positiveRealIdele_fst, ← coe_positiveRealIdele_fst, h]

/-- The homomorphism from the positive real numbers to the ideles is continuous. -/
@[fun_prop]
theorem continuous_positiveRealIdele : Continuous (positiveRealIdele K) := by
  rw [positiveRealIdele, MonoidHom.coe_comp]
  refine (IdeleGroup.continuous_ofInfiniteIdele (𝓞 K) K).comp (Continuous.units_map _ ?_)
  simpa using continuous_infiniteAdeleOfReal.comp NNReal.continuous_coe

/-- The positive real idele `t ^ (1 / [K : ℚ])`, whose idele norm is `t`: a continuous section of
the idele norm with values in the positive real ideles. -/
def positiveRealIdeleNormSection : ℝ≥0ˣ →* IdeleGroup (𝓞 K) K :=
  (positiveRealIdele K).comp (Units.map (NNReal.rpowMonoidHom (Module.finrank ℚ K : ℝ)⁻¹))

/-- `positiveRealIdeleNormSection K t` is the positive real idele of `t ^ (1 / [K : ℚ])`. -/
theorem positiveRealIdeleNormSection_apply (t : ℝ≥0ˣ) :
    positiveRealIdeleNormSection K t =
      positiveRealIdele K (Units.map (NNReal.rpowMonoidHom (Module.finrank ℚ K : ℝ)⁻¹) t) :=
  (rfl)

/-- The section `positiveRealIdeleNormSection` of the idele norm is continuous. -/
@[fun_prop]
theorem continuous_positiveRealIdeleNormSection : Continuous (positiveRealIdeleNormSection K) :=
  (continuous_positiveRealIdele K).comp <| Continuous.units_map _ <|
    NNReal.continuous_rpow_const (by positivity)

variable {K}

/-- The idele norm of `positiveRealIdeleNormSection K t` is `t`. -/
@[simp]
theorem ideleNorm_positiveRealIdeleNormSection (t : ℝ≥0ˣ) :
    ideleNorm (positiveRealIdeleNormSection K t) = t := by
  refine Units.ext (NNReal.coe_injective ?_)
  rw [positiveRealIdeleNormSection_apply, coe_ideleNorm_positiveRealIdele, Units.coe_map,
    NNReal.rpowMonoidHom_apply, ← NNReal.coe_pow,
    NNReal.rpow_inv_natCast_pow _ Module.finrank_pos.ne']

/-- `positiveRealIdeleNormSection` recovers a positive real idele from its idele norm. -/
@[simp]
theorem positiveRealIdeleNormSection_ideleNorm_positiveRealIdele (s : ℝ≥0ˣ) :
    positiveRealIdeleNormSection K (ideleNorm (positiveRealIdele K s)) = positiveRealIdele K s := by
  have h : ((ideleNorm (positiveRealIdele K s) : ℝ≥0ˣ) : ℝ≥0) = (s : ℝ≥0) ^ Module.finrank ℚ K :=
    NNReal.coe_injective (by rw [coe_ideleNorm_positiveRealIdele, NNReal.coe_pow])
  rw [positiveRealIdeleNormSection_apply]
  congr 1
  refine Units.ext ?_
  rw [Units.coe_map, NNReal.rpowMonoidHom_apply, h,
    NNReal.pow_rpow_inv_natCast _ Module.finrank_pos.ne']

end TauCeti.GlobalNumberFields
