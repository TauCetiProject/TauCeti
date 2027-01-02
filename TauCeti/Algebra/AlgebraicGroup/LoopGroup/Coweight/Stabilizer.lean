/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Representability
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Coweight.Basic
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Rescale
public import TauCeti.Algebra.AlgebraicGroup.LoopGroup.Stabilizer
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell

/-!
# The stabilizer of `t^λ` in the positive loop group

Let `G = Spec H` be an affine group over `k` and `λ` a cocharacter of `G`, with associated loop
`t^λ ∈ LG(k)`, the value of `λ` at `t`. This file describes the stabilizer
`L⁺G ∩ t^λ L⁺G t^(-λ)` of `t^λ` in the positive loop group, and shows that it is geometrically
connected if `G` is smooth and connected over a field.

The functions on `G` are graded by the weights of `λ` acting by conjugation, and conjugation by
`t^(-λ)` multiplies the value of a positive loop at a function of weight `n` by `t^(-n)`. So `g` is
in the stabilizer exactly when `t^n` divides its values on functions of weight `n`, for `n ≥ 0`.
This condition is stable under the rescalings `g(t) ↦ g(c t)`, for every scalar `c` including `0`,
which contract the stabilizer to its subgroup of constant loops. The constant loops in the
stabilizer are the dynamic parabolic of the opposite cocharacter, which is connected.

## Main results

* `TauCeti.Cocharacter.mem_positiveLoopStabilizer_loopPoint_iff`: the description of the stabilizer
  by divisibility.
* `TauCeti.Cocharacter.constantPositiveLoop_mem_positiveLoopStabilizer_loopPoint_iff`: the constant
  loops in the stabilizer are the points of a dynamic parabolic.
* `TauCeti.Cocharacter.parabolic_oppositeCocharacter_le_positiveLoopStabilizer_loopPoint`: the
  points over `R⟦t⟧` of this dynamic parabolic are in the stabilizer.
* `TauCeti.Cocharacter.exists_congruenceSubgroup_le_positiveLoopStabilizer_loopPoint`: if `G` is of
  finite type, then the stabilizer contains a congruence subgroup.
* `geometricallyConnectedCommHopfAlgProperty_quotient_positiveLoopStabilizerHopfIdeal_loopPoint`:
  the stabilizer is geometrically connected.

## References

* X. Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
  IAS/Park City Math. Ser. 24 (2017), Section 2.1.
* M. Kisin, R. Zhou, *Independence of ℓ for Frobenius conjugacy classes attached to abelian
  varieties*, Lemma 5.2.5, for the use of its connectedness.
-/

public section

open WithConv PowerSeries TauCeti.HopfAlgebra
open scoped LaurentPolynomial LaurentSeries

universe u v w

-- The coefficientwise `k`-algebra structure on Laurent series, as in `CommAlgCat.laurentSeries`.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.Cocharacter

section CommRing

variable {k : Type u} [CommRing k] {H : Type v} [CommRing H] [HopfAlgebra k H]
  {R : Type w} [CommRing R] [Algebra k R] (l : H →ₐc[k] k[T;T⁻¹])

/-- The conjugate `t^(-λ) g t^λ` of a positive loop `g` is the specialization of the universal
conjugate `λ(T) g λ(T)⁻¹` at `T = t⁻¹`. -/
theorem positiveLoopConjInv_loopPoint (g : WithConv (H →ₐ[k] R⟦X⟧)) :
    positiveLoopConjInv (loopPoint k l) R g =
      AlgHom.mapValue ((laurentEval (R := R⸨X⸩) LaurentSeries.unitX⁻¹).restrictScalars k)
        (conjugate R⸨X⸩ l (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g)) := by
  rw [positiveLoopConjInv_apply, extendLoop_loopPoint, BialgHom.mapValue_laurentEval_conjugate,
    loopPoint_def, map_inv, inv_inv]

/-- On a function `h` of weight `n` for the conjugation action of `λ`, the value of `t^(-λ) g t^λ`
is `t ^ (-n) g(h)`. -/
theorem ofConv_positiveLoopConjInv_loopPoint_conjugationCoeff (g : WithConv (H →ₐ[k] R⟦X⟧))
    (n : ℤ) (h : H) :
    (positiveLoopConjInv (loopPoint k l) R g).ofConv (conjugationCoeff l n h) =
      HahnSeries.ofPowerSeries ℤ R (g.ofConv (conjugationCoeff l n h)) *
        HahnSeries.single (-n) 1 := by
  -- Specialize the formula for the universal conjugate of `g` at `T = t⁻¹`.
  have hconj := congrArg (laurentEval (R := R⸨X⸩) (LaurentSeries.unitX : R⸨X⸩ˣ)⁻¹)
    (conjugate_ofConv_coeff_conjugationAlgHom l
      (AlgHom.mapValue (HahnSeries.ofPowerSeriesAlg ℤ k) g) h n)
  simpa [-conjugate_apply, positiveLoopConjInv_loopPoint, conjugationCoeff_apply,
    AlgHom.mapValue_apply, ← zpow_neg, LaurentSeries.val_unitX_zpow] using hconj

/-- **The stabilizer of `t^λ`.** A positive loop `g` lies in `L⁺G(R) ∩ t^λ L⁺G(R) t^(-λ)` exactly
when `t ^ n` divides its values on the functions of weight `n` for the conjugation action of `λ`,
for all `n ≥ 0`. The functions of weight `n ≤ 0` impose no condition. -/
theorem mem_positiveLoopStabilizer_loopPoint_iff {g : WithConv (H →ₐ[k] R⟦X⟧)} :
    g ∈ positiveLoopStabilizer (loopPoint k l) R ↔
      ∀ (n : ℕ) (h : H), X ^ n ∣ g.ofConv (conjugationCoeff l n h) := by
  have key (n : ℤ) (h : H) (m : ℤ) :
      ((positiveLoopConjInv (loopPoint k l) R g).ofConv (conjugationCoeff l n h)).coeff m =
        (HahnSeries.ofPowerSeries ℤ R (g.ofConv (conjugationCoeff l n h))).coeff (m + n) := by
    rw [ofConv_positiveLoopConjInv_loopPoint_conjugationCoeff]
    simpa using HahnSeries.coeff_mul_single_add (r := (1 : R))
      (x := HahnSeries.ofPowerSeries ℤ R (g.ofConv (conjugationCoeff l n h))) (a := m + n) (b := -n)
  rw [mem_positiveLoopStabilizer_iff_forall_coeff_eq_zero]
  constructor
  · intro hg n h
    rw [X_pow_dvd_iff]
    intro m hm
    have := hg (conjugationCoeff l n h) (m - n) (by omega)
    rwa [key, sub_add_cancel, HahnSeries.ofPowerSeries_apply_coeff] at this
  · intro hg h m hm
    -- `h` is the sum of its components of the various weights.
    have hsum : h = (conjugationAlgHom l h).coeff.sum fun n _ ↦ conjugationCoeff l n h := by
      exact (sum_coeff_conjugationAlgHom l h).symm.trans
        (Finsupp.sum_congr fun n _ ↦ (conjugationCoeff_apply l n h).symm)
    rw [hsum, Finsupp.sum, map_sum, HahnSeries.coeff_sum]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [key, PowerSeries.coeff_coe]
    split_ifs with hmn
    · rfl
    obtain ⟨n, rfl⟩ : ∃ n' : ℕ, n = n' := ⟨n.toNat, by omega⟩
    exact X_pow_dvd_iff.mp (hg n h) _ (by omega)

/-- The stabilizer of `t^λ` in `L⁺G` is stable under the rescalings `g(t) ↦ g(c t)`. -/
theorem positiveLoopRescale_mem_positiveLoopStabilizer_loopPoint (c : R)
    {g : WithConv (H →ₐ[k] R⟦X⟧)} (hg : g ∈ positiveLoopStabilizer (loopPoint k l) R) :
    positiveLoopRescale k H R c g ∈ positiveLoopStabilizer (loopPoint k l) R := by
  rw [mem_positiveLoopStabilizer_loopPoint_iff] at hg ⊢
  intro n h
  have := hg n h
  rw [X_pow_dvd_iff] at this ⊢
  intro m hm
  rw [ofConv_positiveLoopRescale_apply, coeff_rescale, this m hm, mul_zero]

/-- The points over `R⟦t⟧` of the dynamic parabolic of the opposite cocharacter `-λ` lie in the
stabilizer of `t^λ`. -/
theorem parabolic_oppositeCocharacter_le_positiveLoopStabilizer_loopPoint :
    parabolic R⟦X⟧ l.oppositeCocharacter ≤ positiveLoopStabilizer (loopPoint k l) R := by
  intro g hg
  rw [mem_positiveLoopStabilizer_loopPoint_iff]
  intro n h
  obtain rfl | hn := eq_or_ne n 0
  · simp
  · have := ofConv_coeff_conjugationAlgHom_eq_zero_of_mem_parabolic hg h (n := -n) (by omega)
    rw [BialgHom.coeff_conjugationAlgHom_oppositeCocharacter, neg_neg] at this
    rw [conjugationCoeff_apply, this]
    exact dvd_zero _

/-- **The stabilizer of `t^λ` contains a congruence subgroup**, for an affine group of finite type.
The level `N` depends only on `λ`: the stabilizer over every `k`-algebra `R` contains the positive
loops over `R` congruent to `1` modulo `t ^ N`. -/
theorem exists_congruenceSubgroup_le_positiveLoopStabilizer_loopPoint [Algebra.FiniteType k H] :
    ∃ N : ℕ, ∀ (R : Type w) [CommRing R] [Algebra k R],
      congruenceSubgroup k H (Ideal.span {(X : R⟦X⟧) ^ N}) ≤
        positiveLoopStabilizer (loopPoint k l) R := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  -- Take `N` at least as large as all weights of the generators `s`.
  refine ⟨s.sup fun h ↦ (conjugationAlgHom l h).coeff.support.sup Int.toNat, fun R _ _ g hg ↦ ?_⟩
  have hinj : Function.Injective (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩) := by
    simpa only [HahnSeries.coe_ofPowerSeriesAlg] using HahnSeries.ofPowerSeries_injective
  rw [mem_positiveLoopStabilizer_iff, MonoidHom.mem_range, ← MonoidHom.mem_mrange,
    AlgHom.mem_mrange_mapValue_iff hinj]
  suffices h : ⊤ ≤ (HahnSeries.ofPowerSeriesAlg ℤ k : R⟦X⟧ →ₐ[k] R⸨X⸩).range.comap
      (positiveLoopConjInv (loopPoint k l) R g).ofConv from fun x ↦ h (Algebra.mem_top (R := k))
  rw [← hs, Algebra.adjoin_le_iff]
  intro h hh
  rw [SetLike.mem_coe, Subalgebra.mem_comap, ← sum_coeff_conjugationAlgHom l h,
    Finsupp.sum, map_sum]
  refine sum_mem fun n hn ↦ ?_
  rw [← conjugationCoeff_apply, ofConv_positiveLoopConjInv_loopPoint_conjugationCoeff]
  obtain hn0 | hn0 := le_or_gt n 0
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    exact ⟨g.ofConv (conjugationCoeff l (-m) h) * X ^ m, by simp [HahnSeries.ofPowerSeries_X_pow]⟩
  · -- For `n > 0` the value of `g` is divisible by `t ^ N`, and `n ≤ N`.
    lift n to ℕ using hn0.le
    have hgn := mem_congruenceSubgroup_iff.mp hg ((conjugationAlgHom l h).coeff n)
    rw [BialgHom.counit_coeff_conjugationAlgHom, ite_eq_right hn0.ne', map_zero, sub_zero,
      Ideal.mem_span_singleton] at hgn
    have hnN : n ≤ s.sup fun h ↦ (conjugationAlgHom l h).coeff.support.sup Int.toNat :=
      (Finset.le_sup (f := Int.toNat) hn).trans
        (Finset.le_sup (f := fun h ↦ (conjugationAlgHom l h).coeff.support.sup Int.toNat) hh)
    obtain ⟨q, hq⟩ := (pow_dvd_pow X hnN).trans hgn
    refine ⟨q, ?_⟩
    rw [conjugationCoeff_apply, hq, mul_comm (X ^ n) q, map_mul, HahnSeries.ofPowerSeries_X_pow,
      mul_assoc, HahnSeries.single_mul_single]
    simp

/-- The constant loops in the stabilizer of `t^λ` are the points of the dynamic parabolic of the
opposite cocharacter `-λ`. -/
theorem constantPositiveLoop_mem_positiveLoopStabilizer_loopPoint_iff {g : WithConv (H →ₐ[k] R)} :
    constantPositiveLoop k H R g ∈ positiveLoopStabilizer (loopPoint k l) R ↔
      g ∈ parabolic R l.oppositeCocharacter := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
  · rw [mem_positiveLoopStabilizer_loopPoint_iff] at hg
    refine mem_parabolic_iff_forall_coeff_conjugate_eq_zero.mpr fun h n hn ↦ ?_
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    rw [coeff_conjugate_oppositeCocharacter, neg_neg, coeff_conjugate, ← conjugationCoeff_apply]
    simpa using X_pow_dvd_iff.mp (hg m h) 0 (by omega)
  · have hc : constantPositiveLoop k H R g =
        AlgHom.mapValue (IsScalarTower.toAlgHom k R R⟦X⟧) g :=
      WithConv.ofConv_injective <| AlgHom.ext fun h ↦ by simp [AlgHom.mapValue_apply]
    rw [hc]
    exact parabolic_oppositeCocharacter_le_positiveLoopStabilizer_loopPoint l
      (parabolic_le_comap _ hg)

end CommRing

section Field

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- **The stabilizer of `t^λ` in `L⁺G` is geometrically connected**, for a smooth connected affine
group `G = Spec H` over a field `k` and a cocharacter `λ` of `G`. -/
theorem geometricallyConnectedCommHopfAlgProperty_quotient_positiveLoopStabilizerHopfIdeal_loopPoint
    [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)] (l : H →ₐc[k] k[T;T⁻¹]) :
    geometricallyConnectedCommHopfAlgProperty k
      (CommHopfAlgCat.quotient (.of k _) (positiveLoopStabilizerHopfIdeal (loopPoint k l))) := by
  have : ConnectedSpace (PrimeSpectrum
      (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)) :=
    (BialgHom.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
      l.oppositeCocharacter).connectedSpace
  refine geometricallyConnectedCommHopfAlgProperty_quotient_of_positiveLoopRescale_mem _
    (parabolicDefiningHopfIdeal l.oppositeCocharacter)
    (fun R _ _ ↦ positiveLoopStabilizer (loopPoint k l) R) (fun R _ _ g ↦
      mem_quotientPointsSubgroup_positiveLoopStabilizerHopfIdeal_iff _ g)
    (fun R _ _ c g hg ↦ positiveLoopRescale_mem_positiveLoopStabilizer_loopPoint l c hg)
    fun R _ _ g ↦ ?_
  rw [constantPositiveLoop_mem_positiveLoopStabilizer_loopPoint_iff,
    quotientPointsSubgroup_parabolicDefiningHopfIdeal]

end Field

end TauCeti.Cocharacter
