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
  rw [positiveLoopConjInv_apply, mapValue_loopPoint, BialgHom.mapValue_laurentEval_conjugate,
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
  rw [mem_positiveLoopStabilizer_iff]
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

/-- The constant loops in the stabilizer of `t^λ` are the points of the dynamic parabolic of the
opposite cocharacter `-λ`. -/
theorem constantPositiveLoop_mem_positiveLoopStabilizer_loopPoint_iff {g : WithConv (H →ₐ[k] R)} :
    constantPositiveLoop k H R g ∈ positiveLoopStabilizer (loopPoint k l) R ↔
      g ∈ parabolic R l.oppositeCocharacter := by
  rw [mem_positiveLoopStabilizer_loopPoint_iff, mem_parabolic_iff_forall_coeff_conjugate_eq_zero]
  have hop (h : H) (n : ℤ) : ((conjugate R l.oppositeCocharacter g).ofConv h).coeff n =
      g.ofConv (conjugationCoeff l (-n) h) := by
    rw [conjugate_oppositeCocharacter, conjugationCoeff_apply, ← coeff_conjugate]
    simp [AlgHom.mapValue_apply]
  simp only [hop, ofConv_constantPositiveLoop_apply]
  constructor
  · intro hg h n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by omega⟩
    simpa using X_pow_dvd_iff.mp (hg m h) 0 (by omega)
  · intro hg n h
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    · rw [← neg_neg (n : ℤ), hg h (-n) (by omega), map_zero]
      exact dvd_zero _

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
