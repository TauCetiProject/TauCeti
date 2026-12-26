/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.NumberTheory.NumberField.Units.Signature.Integer
public import TauCeti.RingTheory.Norm.Units
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic

/-!
# Signs of norm classes from a totally complex extension

Let `L/F` be an extension of number fields with `L` totally complex. The norm of an element of `Lˣ`
is positive at every real place of `F`, so the signs at the real places are defined on the quotient
`Fˣ / N_{L/F}(Lˣ)`. If `L/F` is quadratic, this quotient is the first Galois cohomology group of the
norm-one torus of `L/F`, and the signs are the localizations of a class at the real places.

The signs take every value, by weak approximation. The classes with trivial signs are those of the
totally positive elements `a`. If `F` is totally real and `L/F` is quadratic, such a class dies in a
totally real extension: `K = F(√a)` is totally real, and `a = (√a)²` is the norm of `√a` from the
base change `K ⊗ L`.

## Main definitions

* `TauCeti.GlobalNumberFields.normQuotientSignHom`: the signs at the real places of a class in
  `Fˣ / N_{L/F}(Lˣ)`.

## Main results

* `TauCeti.GlobalNumberFields.normGroup_le_totallyPositiveUnits`: norms from a totally complex
  field are totally positive.
* `TauCeti.GlobalNumberFields.normQuotientSignHom_surjective`: every pattern of signs is attained.
* `TauCeti.GlobalNumberFields.normQuotientSignHom_mk_eq_one_iff`: the signs of the class of `a` are
  trivial exactly when `a` is totally positive.
* `TauCeti.GlobalNumberFields.exists_isTotallyReal_map_mem_normGroup`: a totally positive element
  becomes a norm over a totally real extension.

## References

* J. S. Milne, *The action of an automorphism of ℂ on a Shimura variety and its special points*,
  in: Arithmetic and Geometry I, Progress in Mathematics 35 (1983), 239–265, Remark 4.2.
-/

public section

open NumberField NumberField.InfinitePlace
open scoped TensorProduct IntermediateField

namespace TauCeti

/-- For a free algebra `S` of rank `2` over `R`, an element of `Rˣ` with a square root in a
commutative `R`-algebra `K` is a norm from the base change `K ⊗ S`. -/
theorem map_mem_normGroup_baseChange_of_sq_eq {R : Type*} (S : Type*) {K : Type*} [CommRing R]
    [Ring S] [Algebra R S] [Module.Free R S] (h2 : Module.finrank R S = 2) [CommRing K]
    [Algebra R K] {a : Rˣ} {x : K} (hx : x ^ 2 = algebraMap R K a) :
    Units.map (algebraMap R K : R →* K) a ∈ normGroup K (K ⊗[R] S) := by
  have hu : IsUnit x := (isUnit_pow_iff two_ne_zero).mp (hx ▸ a.isUnit.map (algebraMap R K))
  refine range_powMonoidHom_le_normGroup_baseChange R S K ⟨hu.unit, Units.ext ?_⟩
  simpa [h2] using hx

namespace GlobalNumberFields

variable (F L : Type*) [Field F] [Field L] [NumberField L] [Algebra F L]

section TotallyComplex

variable [IsTotallyComplex L]

/-- **Norms from a totally complex field are totally positive.** -/
theorem normGroup_le_totallyPositiveUnits : normGroup F L ≤ totallyPositiveUnits := by
  intro a ha
  obtain ⟨y, hy⟩ := mem_normGroup_iff.mp ha
  have hpos : IsTotallyPositive (y : L) := by simp
  exact mem_totallyPositiveUnits.mpr (hy ▸ hpos.norm F y.ne_zero)

/-- The signs at the real places of `F` of a class in `Fˣ / N_{L/F}(Lˣ)`, for a totally complex
extension `L`. -/
noncomputable def normQuotientSignHom :
    Fˣ ⧸ normGroup F L →* ({w : InfinitePlace F // w.IsReal} → ℤˣ) :=
  QuotientGroup.lift (normGroup F L) signHom fun a ha ↦
    (signHom_eq_one_iff a).mpr <|
      mem_totallyPositiveUnits.mp (normGroup_le_totallyPositiveUnits F L ha)

@[simp]
theorem normQuotientSignHom_mk (a : Fˣ) :
    normQuotientSignHom F L (a : Fˣ ⧸ normGroup F L) = signHom a :=
  (rfl)

/-- **Every pattern of signs at the real places is the pattern of a norm class.** -/
theorem normQuotientSignHom_surjective [NumberField F] :
    Function.Surjective (normQuotientSignHom F L) := fun s ↦
  let ⟨a, ha⟩ := signHom_surjective s
  ⟨a, ha⟩

/-- The class of `a` has trivial signs exactly when `a` is totally positive. -/
theorem normQuotientSignHom_mk_eq_one_iff (a : Fˣ) :
    normQuotientSignHom F L (a : Fˣ ⧸ normGroup F L) = 1 ↔ IsTotallyPositive (a : F) := by
  rw [normQuotientSignHom_mk, signHom_eq_one_iff]

variable {F}

/-- An element that is negative at a real place is not a norm from a totally complex field. For
example, `-1` is not a norm from `ℚ(i)` to `ℚ`. -/
theorem notMem_normGroup_of_neg {a : Fˣ} {w : InfinitePlace F} (hw : w.IsReal)
    (ha : embedding_of_isReal hw (a : F) < 0) : a ∉ normGroup F L := fun h ↦
  ha.not_gt (isTotallyPositive_iff.mp
    (mem_totallyPositiveUnits.mp (normGroup_le_totallyPositiveUnits F L h)) w hw)

end TotallyComplex

variable {F}

/-- **A totally positive element becomes a norm over a totally real extension.** Let `L/F` be a
quadratic extension of a totally real field `F`, and let `a` be totally positive. Then `K = F(√a)`
is totally real, and `a` is a norm from `K ⊗ L` to `K`. -/
theorem exists_isTotallyReal_map_mem_normGroup [NumberField F] [IsTotallyReal F]
    [Algebra.IsQuadraticExtension F L] {a : Fˣ} (ha : IsTotallyPositive (a : F)) :
    ∃ (K : IntermediateField F (AlgebraicClosure F)) (_ : NumberField K), IsTotallyReal K ∧
      (∃ x : K, x ^ 2 = algebraMap F K a) ∧
      Units.map (algebraMap F K : F →* K) a ∈ normGroup K (K ⊗[F] L) := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap F (AlgebraicClosure F) a) two_pos
  have hint : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  have := IntermediateField.adjoin.finiteDimensional hint
  have hgen : Algebra.adjoin F {IntermediateField.AdjoinSimple.gen F x} = ⊤ := by
    rw [← IntermediateField.adjoin.powerBasis_gen hint]
    exact (IntermediateField.adjoin.powerBasis hint).adjoin_gen_eq_top
  have hy : IntermediateField.AdjoinSimple.gen F x ^ 2 = algebraMap F F⟮x⟯ a := Subtype.ext hx
  exact ⟨F⟮x⟯, .of_module_finite F _,
    isTotallyReal_of_sq_eq_of_nonneg hy hgen fun w hw ↦ (isTotallyPositive_iff.mp ha w hw).le,
    ⟨_, hy⟩,
    map_mem_normGroup_baseChange_of_sq_eq L (Algebra.IsQuadraticExtension.finrank_eq_two F L) hy⟩

end GlobalNumberFields

end TauCeti
