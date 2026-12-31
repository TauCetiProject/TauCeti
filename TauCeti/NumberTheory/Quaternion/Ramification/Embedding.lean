/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.QuadraticAlgebra.Extension
import TauCeti.Data.Fin.VecNotation
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.NumberTheory.LocalField.QuadraticForm.Isotropy
import TauCeti.NumberTheory.QuadraticForm.Global.Isotropy
import TauCeti.NumberTheory.Quaternion.Ramification.Subfield
import TauCeti.RingTheory.TensorProduct.IsDomain

/-!
# Quadratic fields that embed in a quaternion algebra over a number field

Let `K/F` be a quadratic extension of a number field `F` and `a`, `b` units of `F`. The field `K`
embeds in the quaternion algebra `ℍ[F,a,b]` if and only if no ramified place of `ℍ[F,a,b]` splits in
`K`, that is, the completion `F_v ⊗[F] K` is a field for every ramified place `v`.

One direction is local: an embedded field stays a field in the division algebra at a ramified place
(`TauCeti.NumberTheory.Quaternion.Ramification.Subfield`). For the other direction write
`K = F(√d)`. The square of the pure quaternion `x i + y j + z k` is `a x² + b y² - a b z²`, so `K`
embeds as soon as the ternary form `⟨a, b, -ab⟩` represents `d` over `F`. By the Hasse–Minkowski
theorem it is enough that it represents `d` at every place. At a place where `ℍ[F,a,b]` is not
ramified the ternary form is isotropic, and it represents every scalar. At a ramified place `d` is
not a square, because `F_v ⊗[F] K` is a field. At a finite place the ternary form represents every
scalar that is not a square, and at a real place it is negative definite, as is `d`.

## Main results

* `TauCeti.QuaternionAlgebra.nonempty_algHom_iff_forall_isField_tensorProduct`: a quadratic
  extension `K` of a number field `F` embeds in `ℍ[F,a,b]` if and only if `F_v ⊗[F] K` is a field
  for every place `v` of `F` at which `ℍ[F,a,b]` is ramified.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288, Springer (2021),
  Proposition 14.6.7.
-/

public section

noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace QuadraticMap

open scoped Quaternion TensorProduct

namespace TauCeti.QuaternionAlgebra

section Places

variable {F K : Type*} [Field F] [NumberField F] [Field K] [Algebra F K] {a b : Fˣ} {x : K} {d : F}

/-- At a finite place where `ℍ[F,a,b]` is split or `K` does not split, the form `⟨a, b, -ab⟩`
represents `d`, where `K = F(√d)`. -/
private theorem represents_unitAtFinitePlace (hx : x ∉ Set.range (algebraMap F K))
    (hxd : x * x = algebraMap F K d) {v : HeightOneSpectrum (𝓞 F)}
    (hv : IsRamifiedAt a b v → IsField (v.adicCompletion F ⊗[F] K)) :
    Represents (weightedSumSquares (v.adicCompletion F)
      ![(v.unitAtFinitePlace a : v.adicCompletion F), v.unitAtFinitePlace b,
        -(v.unitAtFinitePlace a * v.unitAtFinitePlace b)])
      (algebraMap F (v.adicCompletion F) d) := by
  by_cases h : IsRamifiedAt a b v
  · let : Finite (𝓞 F ⧸ v.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
    have := (hv h).isDomain
    let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
    exact represents_weightedSumSquares_neg_mul_of_not_isSquare _ _
      (not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd (v.adicCompletion F))
  · let : Invertible (2 : v.adicCompletion F) := invertibleOfNonzero two_ne_zero
    exact represents_weightedSumSquares_neg_mul_of_hilbertSymbol_eq_one (not_isRamifiedAt_iff.1 h) _

omit [NumberField F] in
/-- At a real place where `ℍ[F,a,b]` is split or `K` does not split, the form `⟨a, b, -ab⟩`
represents `d`, where `K = F(√d)`. -/
private theorem represents_unitAtRealPlace (hx : x ∉ Set.range (algebraMap F K))
    (hxd : x * x = algebraMap F K d) {w : {w : InfinitePlace F // w.IsReal}}
    (hw : IsRamifiedAtReal a b w → letI := (embedding_of_isReal w.property).toAlgebra
      IsField (ℝ ⊗[F] K)) :
    Represents (weightedSumSquares ℝ ![(unitAtRealPlace w a : ℝ), unitAtRealPlace w b,
      -(unitAtRealPlace w a * unitAtRealPlace w b)]) (embedding_of_isReal w.property d) := by
  by_cases h : IsRamifiedAtReal a b w
  · let : Algebra F ℝ := (embedding_of_isReal w.property).toAlgebra
    have := (hw h).isDomain
    have hd : embedding_of_isReal w.property d < 0 := not_le.1 fun hd ↦
      not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd ℝ (Real.isSquare_iff.2 hd)
    have ha := (isRamifiedAtReal_iff.1 h).1
    have hre : Represents (weightedSumSquares ℝ ![(unitAtRealPlace w a : ℝ), unitAtRealPlace w b,
        -(unitAtRealPlace w a * unitAtRealPlace w b)]) (embedding_of_isReal w.property (a : F)) :=
      (represents_iff _ _).2 ⟨Pi.single 0 1, by
        rw [weightedSumSquares_apply_single]
        simp [unitAtRealPlace_apply]⟩
    exact hre.of_isSquare_div ha.ne (Real.isSquare_iff.2 (div_nonneg_of_nonpos hd.le ha.le))
  · let : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
    exact represents_weightedSumSquares_neg_mul_of_hilbertSymbol_eq_one
      (not_isRamifiedAtReal_iff.1 h) _

end Places

/-- **Quadratic subfields of a quaternion algebra over a number field.** A quadratic extension `K`
of a number field `F` embeds in `ℍ[F,a,b]` if and only if no ramified place of `ℍ[F,a,b]` splits in
`K`: for every finite place `v` at which `ℍ[F,a,b]` is ramified, `F_v ⊗[F] K` is a field, and
likewise `ℝ ⊗[F] K` is a field at every ramified real place. -/
theorem nonempty_algHom_iff_forall_isField_tensorProduct {F K : Type*} [Field F] [NumberField F]
    [Field K] [Algebra F K] (hK : Module.finrank F K = 2) (a b : Fˣ) :
    Nonempty (K →ₐ[F] ℍ[F,(a : F),(b : F)]) ↔
      (∀ v : HeightOneSpectrum (𝓞 F), IsRamifiedAt a b v →
        IsField (v.adicCompletion F ⊗[F] K)) ∧
      (∀ w : {w : InfinitePlace F // w.IsReal}, IsRamifiedAtReal a b w →
        letI := (embedding_of_isReal w.property).toAlgebra
        IsField (ℝ ⊗[F] K)) := by
  refine ⟨fun ⟨f⟩ ↦ ⟨fun v hv ↦ isField_tensorProduct_of_isRamifiedAt f hv,
    fun w hw ↦ isField_tensorProduct_of_isRamifiedAtReal f hw⟩, fun ⟨hfin, hreal⟩ ↦ ?_⟩
  obtain ⟨x, d, hx, hxd⟩ := exists_sq_eq_algebraMap_units_of_finrank_eq_two hK
  rw [_root_.sq] at hxd
  -- It is enough that the ternary form `⟨a, b, -ab⟩` of the pure quaternions represents `d`.
  have hxd' : x * x = (d : F) • 1 + (0 : F) • x := by
    rw [hxd, zero_smul, add_zero, Algebra.algebraMap_eq_smul_one]
  refine (QuadraticAlgebra.nonempty_algHom_iff_exists_mul_self_eq hK hx hxd').2 ?_
  simp only [zero_smul, add_zero, ← Algebra.algebraMap_eq_smul_one]
  suffices h : Represents (weightedSumSquares F ![(a : F), b, -(a * b)]) (d : F) by
    obtain ⟨z, hz⟩ := (represents_iff _ _).1 h
    refine ⟨⟨0, z 0, z 1, z 2⟩, ?_⟩
    simp only [weightedSumSquares_apply, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul] at hz
    ext <;> simp [← hz] <;> ring
  refine (QuadraticForm.represents_iff_locallyRepresentsScalar _ (d : F)).2
    ((QuadraticForm.locallyRepresentsScalar_iff _ (d : F)).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
  · rw [(QuadraticForm.atFinitePlaceWeightedSumSquares v _).represents_iff]
    simpa only [← Function.comp_def, Matrix.comp_vec3, map_neg, map_mul, Units.val_mul,
      v.unitAtFinitePlace_apply] using represents_unitAtFinitePlace hx hxd (hfin v)
  · rw [(QuadraticForm.atRealPlaceWeightedSumSquares w _).represents_iff]
    simpa only [← Function.comp_def, Matrix.comp_vec3, map_neg, map_mul, Units.val_mul,
      unitAtRealPlace_apply] using represents_unitAtRealPlace hx hxd (hreal w)

end TauCeti.QuaternionAlgebra
