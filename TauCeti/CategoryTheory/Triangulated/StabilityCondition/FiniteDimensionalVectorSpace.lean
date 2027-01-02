/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Heart

/-!
# Pre-stability conditions on complexes of vector spaces

Let `k` be a division ring and let `C` be the bounded derived category of finite-dimensional
`k`-vector spaces, with `Λ = ℤ` and the Euler characteristic `TauCeti.TriangulatedK0.finrank` as
class map. For a complex number `z` with `0 < arg z`, the standard heart and the central charge
`Z(n) = n z` form a pair `TauCeti.HeartPair.finrankMul k z hz`. All nonzero objects of the heart
have the same phase `arg z / π`, so all of them are semistable.

This is the counterpart on the derived category of the stability function
`CategoryTheory.StabilityFunction.finrankMul` on vector spaces.

## Main definitions

* `TauCeti.HeartPair.finrankMul k z hz`: the standard heart with the central charge `n ↦ n z`.

## Main results

* `TauCeti.HeartPair.phase_finrankMul`: every nonzero object of the heart has phase `arg z / π`.
* `TauCeti.HeartPair.isSemistable_finrankMul`: every nonzero object of the heart is semistable.
* `TauCeti.HeartPair.finrankMul_slicing_P_iff_mem_heart`: the slice of phase `arg z / π` is the
  heart. In particular it contains the vector spaces placed in degree zero
  (`TauCeti.HeartPair.finrankMul_slicing_P_singleFunctor`).
-/

public section

noncomputable section

open CategoryTheory Limits Triangulated TauCeti.DerivedCategory.Bounded

namespace TauCeti.HeartPair

universe w w' u v

variable (k : Type u) [DivisionRing k] [HasDerivedCategory.{w'} (FGModuleCat.{v} k)]
  [EssentiallySmall.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))]
  (z : ℂ) (hz : 0 < z.arg)

/-- The central charge `n ↦ n z` of a nonzero object of the standard heart has argument
`arg z`. -/
private lemma arg_zmultiplesHom_finrank {X : DerivedCategory.Bounded (FGModuleCat.{v} k)}
    (hX : (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X)
    (hX' : ¬ IsZero X) :
    (zmultiplesHom ℂ z (TriangulatedK0.finrank.{w} k (TriangulatedK0.of X))).arg = z.arg := by
  rw [zmultiplesHom_apply, zsmul_eq_mul, ← Complex.ofReal_intCast,
    Complex.arg_ofReal_mul (Int.cast_pos.2 (TriangulatedK0.finrank_of_pos_of_mem_heart hX hX'))]

section StandardHeart

variable
  (h : ∀ X, (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X →
    ¬ IsZero X → 0 < (((zmultiplesHom ℂ z).comp (TriangulatedK0.finrank.{w} k))
      (TriangulatedK0.of X)).arg)
  {X : (_root_.DerivedCategory.TStructure.t
    (C := FGModuleCat.{v} k)).onBounded.heart.FullSubcategory}

/-- All nonzero objects of the standard heart have phase `arg z / π` for the central charge
`n ↦ n z`. -/
private lemma phase_stabilityFunction_finrank (hX : ¬ IsZero X) :
    (TStructure.stabilityFunction _ _ h).phase X = z.arg / Real.pi := by
  rw [← (ObjectProperty.ι _).isZero_obj_iff, ObjectProperty.ι_obj] at hX
  rw [StabilityFunction.phase_apply, TStructure.stabilityFunction_centralCharge_of,
    AddMonoidHom.comp_apply, arg_zmultiplesHom_finrank k z X.property hX]

/-- All nonzero objects of the standard heart are semistable for the central charge `n ↦ n z`, since
they have the same phase. -/
private lemma isSemistable_stabilityFunction_finrank (hX : ¬ IsZero X) :
    (TStructure.stabilityFunction _ _ h).IsSemistable X :=
  ⟨hX, fun _ _ _ hY ↦ (phase_stabilityFunction_finrank k z h hY).trans_le
    (phase_stabilityFunction_finrank k z h hX).ge⟩

end StandardHeart

/-- **The standard heart with the central charge `n ↦ n z`**, for `0 < arg z`. -/
def finrankMul : HeartPair (TriangulatedK0.finrank.{w} k) where
  t := (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded
  bounded := TStructure.onBounded_bounded _
  Z := zmultiplesHom ℂ z
  arg_pos X hX hX' := by rwa [arg_zmultiplesHom_finrank k z hX hX']
  hasHNProperty := by
    refine ⟨fun E ↦ ?_⟩
    by_cases hE : IsZero E
    · exact ⟨.ofIsZero hE⟩
    exact ⟨.single (isSemistable_stabilityFunction_finrank k z _ hE)⟩

/-- The t-structure of `finrankMul k z hz` is the standard one. -/
@[simp]
lemma finrankMul_t : (finrankMul.{w} k z hz).t =
    (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded :=
  (rfl)

/-- The central charge of `finrankMul k z hz` is `n ↦ n z`. -/
@[simp]
lemma finrankMul_Z : (finrankMul.{w} k z hz).Z = zmultiplesHom ℂ z :=
  (rfl)

variable {k z hz}

/-- Every nonzero object of the heart has phase `arg z / π`. -/
theorem phase_finrankMul {X : (finrankMul.{w} k z hz).t.heart.FullSubcategory}
    (hX : ¬ IsZero X) : (finrankMul.{w} k z hz).stabilityFunction.phase X = z.arg / Real.pi := by
  -- The pair has the standard heart by the definition of `finrankMul`. The lemma `finrankMul_t`
  -- cannot rewrite it in the type of `X`.
  exact phase_stabilityFunction_finrank k z (finrankMul.{w} k z hz).arg_pos hX

/-- Every nonzero object of the heart is semistable. -/
theorem isSemistable_finrankMul {X : (finrankMul.{w} k z hz).t.heart.FullSubcategory}
    (hX : ¬ IsZero X) : (finrankMul.{w} k z hz).stabilityFunction.IsSemistable X := by
  -- As in `phase_finrankMul`, the heart is the standard one by the definition of `finrankMul`.
  exact isSemistable_stabilityFunction_finrank k z (finrankMul.{w} k z hz).arg_pos hX

/-- In the pre-stability condition of the pair, the slice of phase `arg z / π` is the standard
heart. -/
theorem finrankMul_slicing_P_iff_mem_heart {E : DerivedCategory.Bounded (FGModuleCat.{v} k)} :
    (finrankMul.{w} k z hz).toPreStabilityCondition.slicing.P (z.arg / Real.pi) E ↔
      (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart E := by
  rw [toPreStabilityCondition_slicing_P_iff_of_mem_Ioc _
    ⟨div_pos hz Real.pi_pos, (div_le_one Real.pi_pos).2 z.arg_le_pi⟩,
    ← finrankMul_t.{w} (k := k) (hz := hz)]
  refine ⟨?_, fun hE ↦ or_iff_not_imp_left.2 fun hE' ↦ ?_⟩
  · rintro (hE | ⟨hE, -⟩)
    exacts [ObjectProperty.prop_of_isZero _ hE, hE]
  · have hX : ¬ IsZero (⟨E, hE⟩ : (finrankMul.{w} k z hz).t.heart.FullSubcategory) := by
      rwa [← (ObjectProperty.ι _).isZero_obj_iff, ObjectProperty.ι_obj]
    exact ⟨hE, isSemistable_finrankMul hX, phase_finrankMul hX⟩

/-- In the pre-stability condition of the pair, a vector space placed in degree zero lies in the
slice of phase `arg z / π`. -/
theorem finrankMul_slicing_P_singleFunctor (V : FGModuleCat.{v} k) :
    (finrankMul.{w} k z hz).toPreStabilityCondition.slicing.P (z.arg / Real.pi)
      ((singleFunctor _ 0).obj V) :=
  finrankMul_slicing_P_iff_mem_heart.2 (singleFunctor_obj_mem_heart V)

end TauCeti.HeartPair
