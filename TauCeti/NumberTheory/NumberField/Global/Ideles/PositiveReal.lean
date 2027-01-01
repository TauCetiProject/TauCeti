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

end TauCeti.GlobalNumberFields
