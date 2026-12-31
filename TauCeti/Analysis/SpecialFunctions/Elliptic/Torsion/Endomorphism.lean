/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Isogeny
public import TauCeti.Analysis.SpecialFunctions.Elliptic.Torsion.Basic

/-!
# Endomorphisms of a lattice curve on division points

Let `Λ = ℤ ω₁ + ℤ ω₂` be a period lattice and `N` a positive integer. The coordinates
`PeriodPair.torsionEquivCoordinates` identify the `N`-torsion `E_Λ[N]` with `(ℤ/Nℤ)²`, the point
`(a₀ ω₁ + a₁ ω₂) / N` having coordinates `a`. In these row coordinates:

* an injective additive endomorphism of `E_Λ(ℂ)` acts on `E_Λ[N]` as right multiplication by a
  matrix `γ ∈ GL(2, ℤ/Nℤ)` (`PeriodPair.exists_gl_forall_torsionEquivCoordinates_symm`);
* the endomorphism `[α]` of a multiplier `α`, with `α ω₁ = A₀₀ ω₁ + A₀₁ ω₂` and
  `α ω₂ = A₁₀ ω₁ + A₁₁ ω₂`, acts as right multiplication by the reduction of `A` modulo `N`
  (`PeriodPair.pointMap_leftOrderEquivHom_torsionEquivCoordinates_symm`).

## Main results

* `PeriodPair.exists_gl_forall_torsionEquivCoordinates_symm`: the matrix of an injective additive
  endomorphism on the `N`-torsion.
* `PeriodPair.pointMap_leftOrderEquivHom_torsionEquivCoordinates_symm`: a multiplier acts on the
  `N`-division points by its integer matrix modulo `N`.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer, 1994, §II.5.
-/

public noncomputable section

open Matrix

namespace PeriodPair

variable (L : PeriodPair) (N : ℕ) [NeZero N]

/-- An injective additive endomorphism of `E_Λ(ℂ)` acts on the `N`-division points, in the
coordinates `PeriodPair.torsionEquivCoordinates`, through a matrix `γ ∈ GL(2, ℤ/Nℤ)`. -/
theorem exists_gl_forall_torsionEquivCoordinates_symm
    (Φ : L.weierstrassCurve.toAffine.Point →+ L.weierstrassCurve.toAffine.Point)
    (hinj : Function.Injective Φ) :
    ∃ γ : GL (Fin 2) (ZMod N), ∀ a : Fin 2 → ZMod N,
      ((L.torsionEquivCoordinates N).symm (a ᵥ* (γ : Matrix (Fin 2) (Fin 2) (ZMod N))) :
        L.weierstrassCurve.toAffine.Point) = Φ ((L.torsionEquivCoordinates N).symm a) := by
  set c := L.torsionEquivCoordinates N
  -- the action of `Φ` on the `N`-torsion, in coordinates
  set T : (Fin 2 → ZMod N) →+ (Fin 2 → ZMod N) := c.toAddMonoidHom.comp
    ((TauCeti.torsionByMap (N : ℤ) Φ.toIntLinearMap).toAddMonoidHom.comp c.symm.toAddMonoidHom)
  have hT (a : Fin 2 → ZMod N) :
      (c.symm (T a) : L.weierstrassCurve.toAffine.Point) = Φ (c.symm a) := by
    simp [T]
  have hTinj : Function.Injective T :=
    c.injective.comp ((TauCeti.injective_torsionByMap (f := Φ.toIntLinearMap) hinj).comp
      c.symm.injective)
  -- `T` is `ℤ/Nℤ`-linear, so it is right multiplication by a matrix, invertible as `T` is bijective
  set A := (LinearMap.toMatrix' (T.toZModLinearMap N))ᵀ
  have hA (a : Fin 2 → ZMod N) : a ᵥ* A = T a := by
    rw [vecMul_transpose, LinearMap.toMatrix'_mulVec, AddMonoidHom.coe_toZModLinearMap]
  have hunit : IsUnit A := by
    rw [← vecMul_surjective_iff_isUnit]
    intro b
    obtain ⟨a, ha⟩ := (Finite.injective_iff_surjective.mp hTinj) b
    exact ⟨a, (hA a).trans ha⟩
  exact ⟨hunit.unit, fun a ↦ by rw [hunit.unit_spec, hA, hT]⟩

/-- A multiplier `α` of `Λ` with integer matrix `A` in the basis `(ω₁, ω₂)` acts on the
`N`-division points by the reduction of `A` modulo `N`. -/
theorem pointMap_leftOrderEquivHom_torsionEquivCoordinates_symm {α : ℂ}
    {A : Matrix (Fin 2) (Fin 2) ℤ} (hα : α ∈ L.lattice.leftOrder)
    (h₁ : α * L.ω₁ = A 0 0 * L.ω₁ + A 0 1 * L.ω₂) (h₂ : α * L.ω₂ = A 1 0 * L.ω₁ + A 1 1 * L.ω₂)
    (a : Fin 2 → ZMod N) :
    (L.leftOrderEquivHom ⟨α, hα⟩).pointMap
        ((L.torsionEquivCoordinates N).symm a : L.weierstrassCurve.toAffine.Point) =
      (L.torsionEquivCoordinates N).symm (a ᵥ* A.map (Int.castRingHom (ZMod N))) := by
  rw [coe_torsionEquivCoordinates_symm, coe_torsionEquivCoordinates_symm,
    pointMap_leftOrderEquivHom_weierstrassPoint]
  have hz : α * (((a 0).val * L.ω₁ + (a 1).val * L.ω₂) / N) =
      ((((a 0).val * A 0 0 + (a 1).val * A 1 0 : ℤ) : ℂ) * L.ω₁ +
        (((a 0).val * A 0 1 + (a 1).val * A 1 1 : ℤ) : ℂ) * L.ω₂) / N := by
    push_cast
    linear_combination ((a 0).val / N : ℂ) * h₁ + ((a 1).val / N : ℂ) * h₂
  set b := a ᵥ* A.map (Int.castRingHom (ZMod N))
  have hb : ((b 0).val * L.ω₁ + (b 1).val * L.ω₂) / (N : ℂ) =
      ((((b 0).val : ℤ) : ℂ) * L.ω₁ + (((b 1).val : ℤ) : ℂ) * L.ω₂) / N := by
    simp only [Int.cast_natCast]
  rw [hz, hb]
  apply L.weierstrassPoint_div_eq_of_intCast_eq <;>
    simp [b, vecMul, dotProduct, Fin.sum_univ_two]

end PeriodPair
