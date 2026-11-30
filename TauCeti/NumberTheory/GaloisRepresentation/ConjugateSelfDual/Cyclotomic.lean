/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GaloisRepresentation.ConjugateSelfDual
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Character
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.Subgroup.Centralizer
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Rational
import TauCeti.NumberTheory.Padics.PrincipalUnits
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.Algebra.Polynomial.Roots

/-!
# Conjugate self-duality of inverse cyclotomic powers

For a number field `E` inside an algebraic closure of `ℚ`, the inverse cyclotomic
character on `Gal(ℚᵃˡᵍ/E)` has distinct powers. The direct sum of its first `t`
powers is conjugate self-dual for the action of any lift that normalizes this Galois
group. This gives the diagonal example in §1.2 of Congruences of Twisted Theta Lifts.
-/

@[expose] public noncomputable section

namespace TauCeti.ConjSelfDual

open scoped Polynomial

variable {ℓ : ℕ} [Fact ℓ.Prime] {K : Type*} [Field K]

/-- The inverse `ℓ`-adic cyclotomic character on the subgroup of `G_ℚ` fixing `E`, with
coefficients mapped from `ℚ_[ℓ]` to `K`. -/
def inverseCyclotomicCharacter (E : IntermediateField ℚ (AlgebraicClosure ℚ))
    (ι : ℚ_[ℓ] →+* K) : E.fixingSubgroup →* K :=
  ι.toMonoidHom.comp ((PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom.comp
    ((Units.coeHom ℤ_[ℓ]).comp (((localCyclotomicCharacter ℓ ℚ)⁻¹).comp E.fixingSubgroup.subtype)))

private theorem infinite_range_inverseCyclotomicCharacter
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
    (ι : ℚ_[ℓ] →+* K) : (Set.range (inverseCyclotomicCharacter E ι)).Infinite := by
  let H := E.fixingSubgroup
  let cyc := localCyclotomicCharacter ℓ ℚ
  let U := H.map cyc
  have : H.FiniteIndex :=
    ⟨E.finrank_eq_fixingSubgroup_index ▸ (Module.finrank_pos : 0 < Module.finrank ℚ E).ne'⟩
  have : U.FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective H (surjective_localCyclotomicCharacter_rat ℓ)
  have : Infinite ℤ_[ℓ]ˣ :=
    Infinite.of_injective (fun x : unitsPrincipal ℓ 1 ↦ (x : ℤ_[ℓ]ˣ)) Subtype.val_injective
  have : Infinite U := by
    rw [← not_finite_iff_infinite]
    intro h
    exact not_finite_iff_infinite.mpr (inferInstance : Infinite ℤ_[ℓ]ˣ)
      ((finite_iff_subgroup_quotient U).mpr ⟨h, inferInstance⟩)
  have hinj : Function.Injective (fun u : U ↦
      ι (PadicInt.Coe.ringHom (p := ℓ) ((u.val⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]))) :=
    ι.injective.comp (Subtype.val_injective.comp
      (Units.val_injective.comp (inv_injective.comp Subtype.val_injective)))
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨⟨u, hu⟩, rfl⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hu
  exact ⟨⟨g, hg⟩, rfl⟩

/-- The first `t` inverse cyclotomic powers on `Gal(ℚᵃˡᵍ/E)` are conjugate self-dual.
The element `c` acts by conjugation as an element of the normalizer of the fixing subgroup,
as does a lift of complex conjugation that preserves `E`. -/
theorem isConjSelfDual_diagonalRep_inverseCyclotomicCharacter
    (E : IntermediateField ℚ (AlgebraicClosure ℚ)) [FiniteDimensional ℚ E]
    [TopologicalSpace K] [ContinuousMul K] (ι : ℚ_[ℓ] →+* K) (hι : Continuous ι)
    (c : Subgroup.normalizer (↑E.fixingSubgroup : Set Gal(AlgebraicClosure ℚ/ℚ))) (t : ℕ) :
    IsConjSelfDual (E.fixingSubgroup.normalizerMonoidHom c) (inverseCyclotomicCharacter E ι) t
      (diagonalRep (inverseCyclotomicCharacter E ι) t) := by
  let χ := inverseCyclotomicCharacter E ι
  refine isConjSelfDual_diagonalRep _ χ ?_ ?_ ?_
  · have hcoe : Continuous (PadicInt.Coe.ringHom (p := ℓ)) := continuous_subtypeVal
    exact hι.comp (hcoe.comp (Units.continuous_coe_inv.comp
      ((localCyclotomicCharacter_continuous ℓ ℚ).comp continuous_subtypeVal)))
  · intro g
    let cyc := localCyclotomicCharacter ℓ ℚ
    let d : Field.absoluteGaloisGroup ℚ := c.val
    let x : Field.absoluteGaloisGroup ℚ := g.val
    have hconj : cyc (d * x * d⁻¹) = cyc x := by
      rw [map_mul, map_mul, map_inv, mul_comm (cyc d) (cyc x), mul_inv_cancel_right]
    exact congrArg (fun u : ℤ_[ℓ]ˣ ↦ ι (PadicInt.Coe.ringHom (p := ℓ) ↑u⁻¹)) hconj
  · intro i j hij
    have hpoly : (Polynomial.X : K[X]) ^ (i : ℕ) = Polynomial.X ^ (j : ℕ) := by
      refine Polynomial.eq_of_infinite_eval_eq _ _
        ((infinite_range_inverseCyclotomicCharacter E ι).mono ?_)
      rintro _ ⟨g, rfl⟩
      simpa only [Set.mem_ofPred_eq, Polynomial.eval_pow, Polynomial.eval_X, MonoidHom.pow_apply]
        using DFunLike.congr_fun hij g
    apply Fin.ext
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hpoly

end TauCeti.ConjSelfDual
