/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.OrderedCover
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over
import TauCeti.CategoryTheory.Monoidal.Cartesian.TensorPow

/-!
# Addition of relative effective Cartier divisors

The product of the ideal sheaves defines addition on the representing schemes of
fixed-degree relative effective Cartier divisors. For a smooth proper relative curve this
addition is finite locally free of rank `(m + n).choose m`. The product of the two ordered
covers factors the ordered cover of degree `m + n` through addition.

## References

* The Stacks Project, [Tag 0B9J](https://stacks.math.columbia.edu/tag/0B9J).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
  Opposite

universe u

noncomputable section

namespace TauCeti.AlgebraicGeometry

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
  {H : ℕ → Over S}
  (e : ∀ n, (relativeEffectiveCartierDegreeSubfunctor f n).toFunctor.RepresentableBy (H n))

private theorem orderedDivisorCover_prod_comp_effectiveCartierSum (m n : ℕ) :
    (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n) ≫
      (e m).effectiveCartierSum (e n) (e (m + n)) =
    (tensorPowSumIso (Over.mk f) m n).hom ≫ orderedDivisorCover f e (m + n) := by
  apply (e (m + n)).homEquiv.injective
  apply Subtype.ext
  let G := Over.mk f
  let x := fst (tensorPow G m) (tensorPow G n)
  let y := snd (tensorPow G m) (tensorPow G n)
  have ht : orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n =
      lift (x ≫ orderedDivisorCover f e m) (y ≫ orderedDivisorCover f e n) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [x, y, G]
  have hcoord (k : ℕ) {T : Over S} (u : T ⟶ tensorPow G k) :
      ((e k).homEquiv (u ≫ orderedDivisorCover f e k)).val =
        ∏ i, (graphDivisor f).app (op T) (u ≫ tensorPow.π G k i) := by
    have hu := tensorPow.comp_lift u k (tensorPow.π G k)
    rw [tensorPow.lift_π, Category.comp_id] at hu
    simpa only [← hu] using
      homEquiv_lift_comp_orderedDivisorCover_val f e k (fun i ↦ u ≫ tensorPow.π G k i)
  have hswap : (tensorPowSumIso G m n).hom = lift y x ≫ (tensorPowAddIso G n m).hom :=
    tensorPowSumIso_hom G m n
  rw [ht, (e m).homEquiv_lift_comp_effectiveCartierSum_val (e n) (e (m + n)),
    hcoord, hcoord, hswap, hcoord, mul_comm]
  simpa only [Category.assoc] using
    (prod_lift_tensorPowAddIso (fun u ↦ (graphDivisor f).app _ u) n m y x).symm

private theorem orderedDivisorCover_product_properties (m n : ℕ) :
    let p := (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n).left
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      ∀ t, p.finrank t = m.factorial * n.factorial := by
  rw [tensorHom_def, Over.comp_left]
  let q := orderedDivisorCover f e m
  let r := orderedDivisorCover f e n
  let a := (q ▷ tensorPow (Over.mk f) n).left
  let b := (H m ◁ r).left
  have hpa := Over.isPullback_whiskerRight q (tensorPow (Over.mk f) n)
  have hpb := Over.isPullback_whiskerLeft (H m) r
  have : IsFinite a := MorphismProperty.of_isPullback hpa inferInstance
  have : Flat a := MorphismProperty.of_isPullback hpa inferInstance
  have : LocallyOfFinitePresentation a := MorphismProperty.of_isPullback hpa inferInstance
  have : Surjective a := MorphismProperty.of_isPullback hpa inferInstance
  have : IsFinite b := MorphismProperty.of_isPullback hpb inferInstance
  have : Flat b := MorphismProperty.of_isPullback hpb inferInstance
  have : LocallyOfFinitePresentation b := MorphismProperty.of_isPullback hpb inferInstance
  have : Surjective b := MorphismProperty.of_isPullback hpb inferInstance
  have ha (t : (H m ⊗ tensorPow (Over.mk f) n).left) : a.finrank t = m.factorial :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpa t).trans
      (finrank_orderedDivisorCover_left f e m _)
  have hb (t : (H m ⊗ H n).left) : b.finrank t = n.factorial :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t).trans
      (finrank_orderedDivisorCover_left f e n _)
  exact ⟨inferInstanceAs (IsFinite (a ≫ b)), inferInstanceAs (Flat (a ≫ b)),
    inferInstanceAs (LocallyOfFinitePresentation (a ≫ b)),
    inferInstanceAs (Surjective (a ≫ b)), fun t ↦ by
      rw [Scheme.Hom.finrank_comp a b ha, hb]⟩

private theorem isSeparated_effectiveCartierSum (m n : ℕ) :
    IsSeparated ((e m).effectiveCartierSum (e n) (e (m + n))).left := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hsep (k : ℕ) : IsSeparated (H k).hom :=
    isSeparated_of_representableBy_relativeEffectiveCartierDegreeSubfunctor f k (e k)
  have := hsep m
  have := hsep n
  let a := ((e m).effectiveCartierSum (e n) (e (m + n))).left
  have : IsSeparated (a ≫ (H (m + n)).hom) := by
    rw [Over.w, Over.tensorObj_hom]
    infer_instance
  exact IsSeparated.of_comp a (H (m + n)).hom

/-- Addition of two fixed-degree divisors on a smooth proper relative curve is finite, flat
and locally of finite presentation, with rank the number of ways to choose the first block
from an ordered divisor. -/
theorem effectiveCartierSum_properties (m n : ℕ) :
    let a := ((e m).effectiveCartierSum (e n) (e (m + n))).left
    IsFinite a ∧ Flat a ∧ LocallyOfFinitePresentation a ∧
      ∀ t, a.finrank t = (m + n).choose m := by
  let a := ((e m).effectiveCartierSum (e n) (e (m + n))).left
  let p := (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n).left
  let i := (tensorPowSumIso (Over.mk f) m n).hom.left
  let q := (orderedDivisorCover f e (m + n)).left
  have hcomp : p ≫ a = i ≫ q :=
    congrArg (fun g ↦ g.left) (orderedDivisorCover_prod_comp_effectiveCartierSum f e m n)
  obtain ⟨hpfinite, hpflat, hplfp, hpsurj, hprank⟩ := orderedDivisorCover_product_properties f e m n
  have : IsIso i := inferInstanceAs (IsIso (tensorPowSumIso (Over.mk f) m n).hom.left)
  have : IsFinite (p ≫ a) := hcomp.symm ▸ inferInstanceAs (IsFinite (i ≫ q))
  have : Flat (p ≫ a) := hcomp.symm ▸ inferInstanceAs (Flat (i ≫ q))
  have : LocallyOfFinitePresentation (p ≫ a) :=
    hcomp.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (i ≫ q))
  have : Flat a := Flat.of_comp_surjective p a
  have : LocallyOfFinitePresentation a :=
    LocallyOfFinitePresentation.of_comp_isFinite_flat_surjective p a
  have : IsSeparated a := isSeparated_effectiveCartierSum f e m n
  have : IsFinite a := IsFinite.of_comp_surjective p a
  refine ⟨inferInstance, inferInstance, inferInstance, fun t ↦ ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos n))
  rw [← Scheme.Hom.finrank_comp p a hprank, hcomp, Scheme.Hom.finrank_comp_left_of_isIso,
    finrank_orderedDivisorCover_left]
  simpa only [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc,
    Nat.choose_symm_add (a := m) (b := n)] using
    (Nat.add_choose_mul_factorial_mul_factorial m n).symm

end TauCeti.AlgebraicGeometry
