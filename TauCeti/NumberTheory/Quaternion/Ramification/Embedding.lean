/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Ramification.Basic
import TauCeti.Algebra.QuadraticAlgebra.Extension
import TauCeti.FieldTheory.IntermediateField.Quadratic
import TauCeti.LinearAlgebra.QuadraticForm.Diagonal.Basic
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

/-- If the Hilbert symbol of `a` and `b` is `1`, the form `⟨a, b, -ab⟩` represents every scalar. -/
private theorem represents_of_hilbertSymbol_eq_one {E : Type*} [Field E] [NeZero (2 : E)]
    {a b : Eˣ} (h : hilbertSymbol a b = 1) (d : E) :
    Represents (weightedSumSquares E ![(a : E), b, -(a * b)]) d := by
  let : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  obtain ⟨x, y, hxy⟩ := (hilbertSymbol_eq_one_iff a b).1 h
  refine represents_of_nondegenerate_of_not_anisotropic _
    (nondegenerate_weightedSumSquares_iff.2 fun i ↦ ?_) (fun ha ↦ b.ne_zero ?_) d
  · fin_cases i <;> simp [isRegular_iff_ne_zero]
  · refine congrFun (ha ![(b : E), a * y, x] ?_) 0
    simp only [weightedSumSquares_apply, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul]
    linear_combination (a * b : E) * hxy

/-- Over a local field, the form `⟨a, b, -ab⟩` represents every scalar that is not a square. -/
private theorem represents_of_not_isSquare {E : Type*} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [NeZero (2 : E)] (a b : Eˣ) {d : E}
    (hd : ¬IsSquare d) : Represents (weightedSumSquares E ![(a : E), b, -(a * b)]) d := by
  let : Invertible (2 : E) := invertibleOfNonzero two_ne_zero
  have hd0 : d ≠ 0 := fun h ↦ hd (h ▸ IsSquare.zero)
  have h := neg_mem_unitValueSet_presentedForm_three_of_not_isSquare ![a, b, -(a * b)]
    (-Units.mk0 d hd0) fun ⟨r, hr⟩ ↦ hd ⟨r / (a * b), by
      have := congrArg Units.val hr
      simp only [Matrix.cons_val, Units.val_mul, Units.val_neg, Units.val_mk0] at this
      field_simp
      linear_combination this⟩
  obtain ⟨z, hz⟩ := (represents_iff _ _).1 (mem_unitValueSet.1 h)
  refine (represents_iff _ _).2 ⟨z, ?_⟩
  rw [presentedForm_eq_weightedSumSquares_coe] at hz
  simpa [weightedSumSquares_apply, Fin.sum_univ_three] using hz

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
    exact represents_of_not_isSquare _ _
      (not_isSquare_algebraMap_of_isDomain_tensorProduct hx hxd (v.adicCompletion F))
  · exact represents_of_hilbertSymbol_eq_one (not_isRamifiedAt_iff.1 h) _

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
    refine (represents_iff _ _).2 ⟨![√(embedding_of_isReal w.property d /
      embedding_of_isReal w.property (a : F)), 0, 0], ?_⟩
    simp [weightedSumSquares_apply, Fin.sum_univ_three, unitAtRealPlace_apply,
      Real.mul_self_sqrt (div_nonneg_of_nonpos hd.le ha.le), mul_div_cancel₀ _ ha.ne]
  · exact represents_of_hilbertSymbol_eq_one (not_isRamifiedAtReal_iff.1 h) _

end Places

/-- **Quadratic subfields of a quaternion algebra over a number field.** A quadratic extension `K`
of a number field `F` embeds in `ℍ[F,a,b]` if and only if no ramified place of `ℍ[F,a,b]` splits in
`K`: the tensor product `F_v ⊗[F] K` is a field for every finite place `v` and `ℝ ⊗[F] K` is a field
for every real place at which `ℍ[F,a,b]` is ramified. -/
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
  obtain ⟨x, -, hx, ⟨d, hxd⟩, -⟩ :=
    IntermediateField.exists_sq_mem_range_adjoin_simple_eq_of_finrank_eq_two
      (E := (⊤ : IntermediateField F K)) (IntermediateField.finrank_top'.trans hK)
  replace hx : x ∉ Set.range (algebraMap F K) := mt IntermediateField.mem_bot.2 hx
  rw [_root_.sq] at hxd
  -- It is enough that the ternary form `⟨a, b, -ab⟩` of the pure quaternions represents `d`.
  refine (QuadraticAlgebra.nonempty_algHom_iff_exists_mul_self_eq hK hx hxd).2 ?_
  suffices h : Represents (weightedSumSquares F ![(a : F), b, -(a * b)]) d by
    obtain ⟨z, hz⟩ := (represents_iff _ _).1 h
    refine ⟨⟨0, z 0, z 1, z 2⟩, ?_⟩
    simp only [weightedSumSquares_apply, Fin.sum_univ_three, Matrix.cons_val, smul_eq_mul] at hz
    ext <;> simp [← hz] <;> ring
  refine (QuadraticForm.represents_iff_locallyRepresentsScalar _ d).2
    ((QuadraticForm.locallyRepresentsScalar_iff _ d).2 ⟨fun v ↦ ?_, fun w ↦ ?_⟩)
  · rw [(QuadraticForm.atFinitePlaceWeightedSumSquares v _).represents_iff]
    have hcoeff : (fun i : Fin 3 ↦ algebraMap F (v.adicCompletion F)
        (![(a : F), b, -(a * b)] i)) = ![(v.unitAtFinitePlace a : v.adicCompletion F),
          v.unitAtFinitePlace b, -(v.unitAtFinitePlace a * v.unitAtFinitePlace b)] := by
      funext i
      fin_cases i <;> simp [v.unitAtFinitePlace_apply]
    rw [hcoeff]
    exact represents_unitAtFinitePlace hx hxd (hfin v)
  · rw [(QuadraticForm.atRealPlaceWeightedSumSquares w _).represents_iff]
    have hcoeff : (fun i : Fin 3 ↦ embedding_of_isReal w.property (![(a : F), b, -(a * b)] i)) =
        ![(unitAtRealPlace w a : ℝ), unitAtRealPlace w b,
          -(unitAtRealPlace w a * unitAtRealPlace w b)] := by
      funext i
      fin_cases i <;> simp [unitAtRealPlace_apply]
    rw [hcoeff]
    exact represents_unitAtRealPlace hx hxd (hreal w)

end TauCeti.QuaternionAlgebra
