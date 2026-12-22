/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.Ordered.Cover
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Finite.SurjectiveDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.FiniteFlatDescent
import TauCeti.CategoryTheory.Monoidal.Cartesian.Over

/-!
# Addition of relative effective Cartier divisors

The product of the ideal sheaves defines addition on the representing schemes of
fixed-degree relative effective Cartier divisors. For a smooth proper relative curve this
addition is finite locally free of rank `(m + n).choose m`. The product of the two ordered
covers factors the ordered cover of degree `m + n` through addition.

## References

* The Stacks Project, [Tag 0B9I](https://stacks.math.columbia.edu/tag/0B9I),
  Proposition 44.3.6(3), for the addition morphism and its rank.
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

/-- Concatenating the ordered blocks and taking the ordered divisor cover gives the same
morphism as taking the two ordered covers and adding the resulting divisors. -/
theorem orderedDivisorCover_tensorHom_comp_effectiveCartierSum (m n : ℕ) :
    (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n) ≫
      (e m).effectiveCartierSum (e n) (e (m + n)) =
    ((β_ _ _).hom ≫ (tensorPowAddIso (Over.mk f) n m).hom) ≫
      orderedDivisorCover f e (m + n) := by
  apply (e (m + n)).homEquiv.injective
  apply Subtype.ext
  let G := Over.mk f
  let x := fst (tensorPow G m) (tensorPow G n)
  let y := snd (tensorPow G m) (tensorPow G n)
  have ht : orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n =
      lift (x ≫ orderedDivisorCover f e m) (y ≫ orderedDivisorCover f e n) :=
    (lift_fst_comp_snd_comp _ _).symm
  have hcoord (k : ℕ) {T : Over S} (u : T ⟶ tensorPow G k) :
      ((e k).homEquiv (u ≫ orderedDivisorCover f e k)).val =
        ∏ i, (graphDivisor f).app (op T) (u ≫ tensorPow.π G k i) := by
    have htuple : (fun i ↦ u ≫ tensorPow.π G k i) = tensorPow.homEquiv k u :=
      funext fun i ↦ (tensorPow.homEquiv_apply k u i).symm
    have hu : tensorPow.lift k (fun i ↦ u ≫ tensorPow.π G k i) = u := by
      rw [htuple, ← tensorPow.homEquiv_symm_apply, Equiv.symm_apply_apply]
    simpa only [hu] using
      homEquiv_lift_comp_orderedDivisorCover_val f e k (fun i ↦ u ≫ tensorPow.π G k i)
  have hswap : (β_ (tensorPow G m) (tensorPow G n)).hom = lift y x :=
    lift_snd_fst.symm
  rw [ht, (e m).homEquiv_lift_comp_effectiveCartierSum_val (e n) (e (m + n)),
    hcoord, hcoord, hswap, hcoord, mul_comm]
  simpa only [Category.assoc] using
    (prod_lift_tensorPowAddIso (fun u ↦ (graphDivisor f).app _ u) n m y x).symm

private theorem orderedDivisorCover_product_properties (m n : ℕ) :
    let p := (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n).left
    IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p ∧
      ∀ t, p.finrank t = m.factorial * n.factorial := by
  let q := orderedDivisorCover f e m
  let r := orderedDivisorCover f e n
  have hlfp : LocallyOfFinitePresentation (q ⊗ₘ r).left := by
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @LocallyOfFinitePresentation)
      inferInstance inferInstance (Over.w q).symm (Over.w r).symm
  have hsurj : Surjective (q ⊗ₘ r).left := by
    have : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    rw [Over.tensorHom_left]
    exact MorphismProperty.pullbackMap (P := @Surjective)
      inferInstance inferInstance (Over.w q).symm (Over.w r).symm
  rw [tensorHom_def, Over.comp_left] at hlfp hsurj ⊢
  let a := (q ▷ tensorPow (Over.mk f) n).left
  let b := (H m ◁ r).left
  have hpa := Over.isPullback_whiskerRight q (tensorPow (Over.mk f) n)
  have hpb := Over.isPullback_whiskerLeft (H m) r
  have : IsFinite a := MorphismProperty.of_isPullback hpa inferInstance
  have : Flat a := MorphismProperty.of_isPullback hpa inferInstance
  have : IsFinite b := MorphismProperty.of_isPullback hpb inferInstance
  have : Flat b := MorphismProperty.of_isPullback hpb inferInstance
  have ha (t : (H m ⊗ tensorPow (Over.mk f) n).left) : a.finrank t = m.factorial :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpa t).trans
      (finrank_orderedDivisorCover_left f e m _)
  have hb (t : (H m ⊗ H n).left) : b.finrank t = n.factorial :=
    (Scheme.Hom.finrank_of_isPullback _ _ _ _ hpb t).trans
      (finrank_orderedDivisorCover_left f e n _)
  exact ⟨inferInstanceAs (IsFinite (a ≫ b)), inferInstanceAs (Flat (a ≫ b)), hlfp, hsurj,
    fun t ↦ by rw [Scheme.Hom.finrank_comp a b ha, hb]⟩

/-- Addition of two fixed-degree divisors on a smooth proper relative curve is finite, flat
and locally of finite presentation, with rank the number of ways to choose the first block
from an ordered divisor. -/
private theorem effectiveCartierSum_properties (m n : ℕ) :
    let a := ((e m).effectiveCartierSum (e n) (e (m + n))).left
    IsFinite a ∧ Flat a ∧ LocallyOfFinitePresentation a ∧
      ∀ t, a.finrank t = (m + n).choose m := by
  let a := ((e m).effectiveCartierSum (e n) (e (m + n))).left
  let p := (orderedDivisorCover f e m ⊗ₘ orderedDivisorCover f e n).left
  let G := Over.mk f
  let i := ((β_ (tensorPow G m) (tensorPow G n)).hom ≫ (tensorPowAddIso G n m).hom).left
  let q := (orderedDivisorCover f e (m + n)).left
  have hcomp : p ≫ a = i ≫ q := by
    simpa only [i, Over.comp_left] using
      congrArg (fun g ↦ g.left) (orderedDivisorCover_tensorHom_comp_effectiveCartierSum f e m n)
  obtain ⟨hpfinite, hpflat, hplfp, hpsurj, hprank⟩ := orderedDivisorCover_product_properties f e m n
  have : IsIso i := by
    let E := (β_ (tensorPow G m) (tensorPow G n)) ≪≫ tensorPowAddIso G n m
    exact inferInstanceAs (IsIso E.hom.left)
  have : IsFinite (p ≫ a) := hcomp.symm ▸ inferInstanceAs (IsFinite (i ≫ q))
  have : Flat (p ≫ a) := hcomp.symm ▸ inferInstanceAs (Flat (i ≫ q))
  have : LocallyOfFinitePresentation (p ≫ a) :=
    hcomp.symm ▸ inferInstanceAs (LocallyOfFinitePresentation (i ≫ q))
  have : Flat a := Flat.of_comp_surjective p a
  have : LocallyOfFinitePresentation a :=
    LocallyOfFinitePresentation.of_comp_isFinite_flat_surjective p a
  have : IsSeparated a := IsSeparated.of_comp_surjective p a
  have : IsFinite a := IsFinite.of_surjective_of_isIntegralHom_comp p a
  refine ⟨inferInstance, inferInstance, inferInstance, fun t ↦ ?_⟩
  apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos m) (Nat.factorial_pos n))
  rw [← Scheme.Hom.finrank_comp p a hprank, hcomp, Scheme.Hom.finrank_comp_left_of_isIso,
    finrank_orderedDivisorCover_left]
  rw [Nat.choose_symm_add (a := m) (b := n),
    ← Nat.add_choose_mul_factorial_mul_factorial m n]
  ac_rfl

instance (m n : ℕ) : IsFinite ((e m).effectiveCartierSum (e n) (e (m + n))).left :=
  (effectiveCartierSum_properties f e m n).1

instance (m n : ℕ) : Flat ((e m).effectiveCartierSum (e n) (e (m + n))).left :=
  (effectiveCartierSum_properties f e m n).2.1

instance (m n : ℕ) :
    LocallyOfFinitePresentation ((e m).effectiveCartierSum (e n) (e (m + n))).left :=
  (effectiveCartierSum_properties f e m n).2.2.1

/-- The sum morphism has rank equal to the number of choices of the first block. -/
@[simp]
theorem finrank_effectiveCartierSum_left (m n : ℕ) (t : (H (m + n)).left) :
    ((e m).effectiveCartierSum (e n) (e (m + n))).left.finrank t = (m + n).choose m :=
  (effectiveCartierSum_properties f e m n).2.2.2 t

instance (m n : ℕ) : Surjective ((e m).effectiveCartierSum (e n) (e (m + n))).left := by
  exact (Scheme.Hom.one_le_finrank_iff_surjective _).mp fun t ↦ by
    rw [finrank_effectiveCartierSum_left]
    exact Nat.choose_pos (Nat.le_add_right m n)

end TauCeti.AlgebraicGeometry
