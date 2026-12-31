/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Derived.FiniteDimensionalVectorSpace
public import TauCeti.CategoryTheory.Triangulated.StabilityCondition.Heart
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Category.FGModuleCat.Zero
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Checks: pre-stability conditions and hearts

Let `k` be a division ring and let `C` be the bounded derived category of finite-dimensional
`k`-vector spaces, with `Λ = ℤ` and the Euler characteristic `TauCeti.TriangulatedK0.finrank` as
class map. For a complex number `z` with `0 < arg z`, the standard heart and `Z(n) = n z` form a
pair (`finrankHeartPair`): every nonzero object of the heart has phase `arg z / π`, so all of them
are semistable. A vector space placed in degree zero lies in the slice of phase `arg z / π` of the
pre-stability condition of the pair (`slicing_P_singleFunctor`).

The heart determines a pre-stability condition only together with `Z`: for `z = -1` and `z = i`,
that is for the stability functions `-dim` and `i·dim`, the two pre-stability conditions have the
same heart (`tStructure_finrankHeartPair`) and different slicings (`slicing_neg_one_ne_slicing_I`).
A nonzero vector space in degree zero lies in `P(1)` for the first (`slicing_P_one_singleFunctor`)
and in `P(1/2)` for the second (`slicing_P_one_half_singleFunctor`).
-/

public section

noncomputable section

open CategoryTheory Limits Triangulated TauCeti.DerivedCategory.Bounded

namespace TauCeti.Examples.PreStabilityCondition

universe w w' u v

variable (k : Type u) [DivisionRing k] [HasDerivedCategory.{w'} (FGModuleCat.{v} k)]
  [EssentiallySmall.{w} (DerivedCategory.Bounded (FGModuleCat.{v} k))]

/-- The Euler characteristic of a nonzero object of the standard heart is a positive integer. -/
private lemma exists_finrank_eq_natCast {X : DerivedCategory.Bounded (FGModuleCat.{v} k)}
    (hX : (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X)
    (hX' : ¬ IsZero X) :
    ∃ n : ℕ, n ≠ 0 ∧ TriangulatedK0.finrank.{w} k (TriangulatedK0.of X) = n := by
  obtain ⟨hle, hge⟩ := (TStructure.mem_heart_iff _ _).1 hX
  have : X.obj.IsLE 0 := (ObjectProperty.tStructure_isLE_iff _ _ _ _).1 hle
  have : X.obj.IsGE 0 := (ObjectProperty.tStructure_isGE_iff _ _ _ _).1 hge
  -- The cohomology of `X` is concentrated in degree zero, and not zero there.
  have h (n : ℤ) (hn : n ≠ 0) : IsZero ((_root_.DerivedCategory.homologyFunctor _ n).obj X.obj) :=
    hn.lt_or_gt.elim (X.obj.isZero_of_isGE 0 n ·) (X.obj.isZero_of_isLE 0 n ·)
  have h₀ : ¬ IsZero ((_root_.DerivedCategory.homologyFunctor _ 0).obj X.obj) := fun h₀ ↦
    hX' <| (ObjectProperty.ι _).isZero_of_isZero_obj <|
      _root_.DerivedCategory.isZero_of_isZero_homology fun n ↦ by
        rcases eq_or_ne n 0 with rfl | hn
        · exact h₀
        · exact h n hn
  rw [FGModuleCat.isZero_iff_subsingleton, not_subsingleton_iff_nontrivial] at h₀
  refine ⟨Module.finrank k ((_root_.DerivedCategory.homologyFunctor (FGModuleCat.{v} k) 0).obj
    X.obj), Module.finrank_pos.ne', ?_⟩
  rw [TriangulatedK0.finrank_of k X (s := {0}) fun n hn ↦ h n (by simpa using hn)]
  simp

variable (z : ℂ) (hz : 0 < z.arg)

/-- The central charge `n ↦ n z` of a nonzero object of the standard heart has argument
`arg z`. -/
private lemma arg_zmultiplesHom_finrank {X : DerivedCategory.Bounded (FGModuleCat.{v} k)}
    (hX : (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X)
    (hX' : ¬ IsZero X) :
    (zmultiplesHom ℂ z (TriangulatedK0.finrank.{w} k (TriangulatedK0.of X))).arg = z.arg := by
  obtain ⟨n, hn, h⟩ := exists_finrank_eq_natCast.{w} k hX hX'
  rw [h, zmultiplesHom_apply, natCast_zsmul, nsmul_eq_mul, Complex.arg_natCast_mul hn]

/-- All nonzero objects of the standard heart have phase `arg z / π` for the central charge
`n ↦ n z`. -/
private lemma phase_stabilityFunction_finrank
    (h : ∀ X, (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded.heart X →
      ¬ IsZero X → 0 < (((zmultiplesHom ℂ z).comp (TriangulatedK0.finrank.{w} k))
        (TriangulatedK0.of X)).arg)
    {X : (_root_.DerivedCategory.TStructure.t
      (C := FGModuleCat.{v} k)).onBounded.heart.FullSubcategory} (hX : ¬ IsZero X) :
    (TStructure.stabilityFunction _ _ h).phase X = z.arg / Real.pi := by
  rw [StabilityFunction.phase_apply, TStructure.stabilityFunction_centralCharge_of,
    AddMonoidHom.comp_apply, arg_zmultiplesHom_finrank k z X.property
      (mt (ObjectProperty.ι _).isZero_of_isZero_obj hX)]

/-- **The standard heart with the central charge `n ↦ n z`**, for `0 < arg z`. All nonzero objects
of the heart have the same phase, so they are semistable. -/
def finrankHeartPair : HeartPair (TriangulatedK0.finrank.{w} k) where
  t := (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded
  bounded := TStructure.onBounded_bounded _
  Z := zmultiplesHom ℂ z
  arg_pos X hX hX' := by rwa [arg_zmultiplesHom_finrank k z hX hX']
  hasHNProperty := by
    refine ⟨fun E ↦ ?_⟩
    by_cases hE : IsZero E
    · exact ⟨.ofIsZero hE⟩
    refine ⟨.single ⟨hE, fun Y i _ hY ↦ le_of_eq ?_⟩⟩
    rw [phase_stabilityFunction_finrank k z _ hY, phase_stabilityFunction_finrank k z _ hE]

/-- The t-structure of `finrankHeartPair k z hz` is the standard one. -/
@[simp]
lemma finrankHeartPair_t : (finrankHeartPair.{w} k z hz).t =
    (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded :=
  (rfl)

/-- The central charge of `finrankHeartPair k z hz` is `n ↦ n z`. -/
@[simp]
lemma finrankHeartPair_Z : (finrankHeartPair.{w} k z hz).Z = zmultiplesHom ℂ z :=
  (rfl)

/-- The t-structure of the pre-stability condition with central charge `n ↦ n z` is the standard
one, for every `z`. -/
theorem tStructure_finrankHeartPair :
    (finrankHeartPair.{w} k z hz).toPreStabilityCondition.slicing.tStructure 0 =
      (_root_.DerivedCategory.TStructure.t (C := FGModuleCat.{v} k)).onBounded := by
  simp

/-- A vector space placed in degree zero lies in the slice of phase `arg z / π`. -/
theorem slicing_P_singleFunctor (V : FGModuleCat.{v} k) :
    (finrankHeartPair.{w} k z hz).toPreStabilityCondition.slicing.P (z.arg / Real.pi)
      ((singleFunctor _ 0).obj V) := by
  by_cases hV : IsZero ((singleFunctor (FGModuleCat.{v} k) 0).obj V)
  · exact ObjectProperty.prop_of_isZero _ hV
  let X : (finrankHeartPair.{w} k z hz).t.heart.FullSubcategory :=
    ⟨(singleFunctor _ 0).obj V, singleFunctor_obj_mem_heart V⟩
  have hX : ¬ IsZero X := fun h ↦ hV ((ObjectProperty.ι _).map_isZero h)
  rw [HeartPair.toPreStabilityCondition_slicing_P, TStructure.semistableSlice_def]
  refine .inr ⟨0, X, ⟨hX, fun Y i _ hY ↦ le_of_eq ?_⟩, ?_, ⟨(shiftFunctorZero _ ℤ).app _⟩⟩
  · exact (phase_stabilityFunction_finrank k z _ hY).trans
      (phase_stabilityFunction_finrank k z _ hX).symm
  · exact (phase_stabilityFunction_finrank k z _ hX).trans (by simp)

/-- For `Z = -dim`, a vector space placed in degree zero lies in `P(1)`. -/
theorem slicing_P_one_singleFunctor (V : FGModuleCat.{v} k) :
    (finrankHeartPair.{w} k (-1) (by simp [Real.pi_pos])).toPreStabilityCondition.slicing.P 1
      ((singleFunctor _ 0).obj V) := by
  simpa [Complex.arg_neg_one, Real.pi_ne_zero] using
    slicing_P_singleFunctor.{w} k (-1) (by simp [Real.pi_pos]) V

/-- For `Z = i·dim`, a vector space placed in degree zero lies in `P(1/2)`. -/
theorem slicing_P_one_half_singleFunctor (V : FGModuleCat.{v} k) :
    (finrankHeartPair.{w} k Complex.I (by simp [Real.pi_pos])).toPreStabilityCondition.slicing.P
      (1 / 2) ((singleFunctor _ 0).obj V) := by
  have h := slicing_P_singleFunctor.{w} k Complex.I (by simp [Real.pi_pos]) V
  rwa [show Complex.I.arg / Real.pi = 1 / 2 by rw [Complex.arg_I]; field_simp] at h

/-- **The heart alone need not determine a pre-stability condition**: the stability functions
`-dim` and `i·dim` give pre-stability conditions with the same heart
(`tStructure_finrankHeartPair`) and different slicings, when there is a nonzero vector space in the
universe considered. -/
theorem slicing_neg_one_ne_slicing_I {V : FGModuleCat.{v} k} (hV : ¬ IsZero V) :
    (finrankHeartPair.{w} k (-1) (by simp [Real.pi_pos])).toPreStabilityCondition.slicing ≠
      (finrankHeartPair.{w} k Complex.I (by simp [Real.pi_pos])).toPreStabilityCondition.slicing :=
  fun h ↦ by
    have h₁ := slicing_P_one_singleFunctor.{w} k V
    rw [h] at h₁
    exact hV <| (_root_.DerivedCategory.singleFunctor _ 0).isZero_of_isZero_obj <|
      (ObjectProperty.ι _).map_isZero <| Slicing.isZero_of_lt _ (by norm_num) h₁
        (slicing_P_one_half_singleFunctor k V)

end TauCeti.Examples.PreStabilityCondition
