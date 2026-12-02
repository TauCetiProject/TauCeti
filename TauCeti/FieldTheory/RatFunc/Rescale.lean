/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.RingTheory.LaurentSeries.Rescale

/-!
# Rescaling rational functions

The diagonal Möbius transformations give the action of the units of the coefficient
field on rational functions by substitution of `q X` for `X`. Expansion at zero intertwines
this action with Laurent series rescaling. Consequently the fixed rational functions
for a shift of infinite order are precisely the elements of the base field.
-/

public noncomputable section

namespace RatFunc

variable {K : Type*} [Field K]

/-- The multiplicative family of automorphisms `f(X) ↦ f(q X)`. -/
def rescale : Kˣ →* (RatFunc K ≃ₐ[K] RatFunc K) where
  toFun q := mobiusAutOf (a := (q : K)) (b := 0) (c := 0) (d := 1) (by simp)
  map_one' := algEquiv_ext (by simp [mobiusOf_def])
  map_mul' q r := algEquiv_ext (by
    simp [mobiusOf_def, AlgEquiv.mul_apply, ← algebraMap_eq_C, mul_left_comm, mul_assoc])

/-- Rescaling sends the rational coordinate to `q X`. -/
@[simp]
theorem rescale_X (q : Kˣ) : rescale q X = C (q : K) * X := by
  simp [rescale, mobiusOf_def]

/-- Rescaling fixes constant rational functions. -/
@[simp]
theorem rescale_C (q : Kˣ) (c : K) : rescale q (C c) = C c :=
  (rescale q).commutes c

end RatFunc

open scoped LaurentSeries RatFunc

namespace TauCeti.LaurentSeries

variable {K : Type*} [Field K]

/-- Laurent expansion at zero intertwines rational and formal rescaling. -/
@[simp]
theorem rescale_algebraMap_ratFunc (q : Kˣ) (f : RatFunc K) :
    rescale q (algebraMap (RatFunc K) K⸨X⸩ f) =
      algebraMap (RatFunc K) K⸨X⸩ (_root_.RatFunc.rescale q f) := by
  let ι := IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩
  have h : (rescale q).toAlgHom.comp ι = ι.comp (_root_.RatFunc.rescale q).toAlgHom := by
    apply RatFunc.algHom_ext
    simp [ι, RatFunc.coe_X, HahnSeries.C_apply, HahnSeries.single_mul_single]
  exact DFunLike.congr_fun h f

end TauCeti.LaurentSeries

namespace RatFunc

variable {K : Type*} [Field K]

/-- An infinite-order rescaling fixes exactly the constant rational functions. -/
theorem rescale_eq_self_iff_mem_range_C {q : Kˣ} (hq : ¬ IsOfFinOrder q) (f : RatFunc K) :
    rescale q f = f ↔ f ∈ Set.range C := by
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (TauCeti.LaurentSeries.rescale_eq_self_iff_mem_range_C hq
      (algebraMap (RatFunc K) K⸨X⸩ f)).mp (by simp [hf])
    exact ⟨c, (algebraMap (RatFunc K) K⸨X⸩).injective ((coe_C c).trans hc)⟩
  · rintro ⟨c, rfl⟩
    simp

end RatFunc
