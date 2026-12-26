/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight.Dual
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.DiagonalTorus.Basic

/-!
# The weight spaces of the representations of `SL₂`

The characters of the diagonal torus `{diag(t, t⁻¹)}` of `SL₂` are the powers `diag(t, t⁻¹) ↦ tⁿ`,
`n : ℤ`. For a representation `V` of `SL₂` over a commutative ring, this file names the subspace
`TauCeti.SpecialLinear.torusWeightSpace V n` of the vectors on which the torus acts through the
`n`-th power, and restates the general facts on weight spaces for these integral weights.

## Main declarations

* `TauCeti.SpecialLinear.torusWeightSpace`: the vectors of weight `n`.
* `TauCeti.SpecialLinear.iSup_torusWeightSpace_eq_top`: the weight spaces span the representation.
* `TauCeti.SpecialLinear.torusWeightSpace_eq_bot_of_exact`: a weight of the middle term of an exact
  sequence is a weight of one of the outer terms.
* `TauCeti.SpecialLinear.torusWeightSpace_dual_eq_bot_iff`: duality negates the weights.
* `TauCeti.SpecialLinear.mem_torusWeightSpace_dual_iff`: a functional has weight `n` exactly when
  it vanishes on the vectors of every weight other than `-n`.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed. (2003), Part I, 2.10 and 2.11.
-/

public section

open Module

namespace TauCeti.SpecialLinear

universe u v

variable {R : Type u} [CommRing R]

/-- **The weight spaces of a representation of `SL₂`.** The submodule of the vectors `v` of a
representation `V` with `diag(t, t⁻¹) • v = tⁿ v`: the vectors of weight `n` in the
fundamental-weight coordinate of the diagonal torus. -/
noncomputable abbrev torusWeightSpace (V : Type v) [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R 2) V] (n : ℤ) : Submodule R V :=
  DiagonalizableGroup.weightSpace V (diagonalTorusCoordinateMap 1 R).hom.toCoalgHom
    (SplitTorus.weightCharacter fun _ ↦ n)

/-- Every character of the diagonal torus of `SL₂` is a power of the fundamental one. -/
theorem exists_weightCharacter_eq (x : Multiplicative (ULift.{u} (Fin 1) →₀ ℤ)) :
    ∃ n : ℤ, (SplitTorus.weightCharacter fun _ ↦ n) = x := by
  refine ⟨Multiplicative.toAdd x ⟨0⟩, Multiplicative.toAdd.injective (Finsupp.ext fun i ↦ ?_)⟩
  obtain ⟨i⟩ := i
  fin_cases i
  simp

/-- The weight spaces of the diagonal torus span every representation of `SL₂`. -/
theorem iSup_torusWeightSpace_eq_top (V : Type v) [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R 2) V] : ⨆ n, torusWeightSpace (R := R) V n = ⊤ := by
  have h := DiagonalizableGroup.isInternal_weightSpace V
    (diagonalTorusCoordinateMap 1 R).hom.toCoalgHom
  refine top_unique (Eq.ge (@DirectSum.IsInternal.submodule_iSup_eq_top (h := h)) |>.trans
    (iSup_le fun x ↦ ?_))
  obtain ⟨n, rfl⟩ := exists_weightCharacter_eq x
  exact le_iSup (fun n ↦ torusWeightSpace (R := R) V n) n

/-- **The weights of an extension.** For an exact sequence `U → V → W` of representations of `SL₂`,
an integer which is a weight of neither `U` nor `W` is not a weight of `V`. -/
theorem torusWeightSpace_eq_bot_of_exact {U V W : Type*} [AddCommMonoid U] [Module R U]
    [Comodule R (coordinateHopfAlgebra R 2) U] [AddCommMonoid V] [Module R V]
    [Comodule R (coordinateHopfAlgebra R 2) V] [AddCommMonoid W] [Module R W]
    [Comodule R (coordinateHopfAlgebra R 2) W]
    {f : Comodule.Hom R (coordinateHopfAlgebra R 2) U V}
    {g : Comodule.Hom R (coordinateHopfAlgebra R 2) V W}
    (hfg : Function.Exact f g) {n : ℤ} (hU : torusWeightSpace (R := R) U n = ⊥)
    (hW : torusWeightSpace (R := R) W n = ⊥) : torusWeightSpace (R := R) V n = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun v hv ↦ ?_
  have hr : v ∈ LinearMap.range f.toLinearMap := (hfg v).mp <| (Submodule.eq_bot_iff _).mp hW _ <|
    DiagonalizableGroup.map_mem_weightSpace _ g hv
  -- A vector of weight `n` in the range of `f` is the image of a vector of weight `n`.
  have hv' := (LinearMap.isStrict_iff.mp (DiagonalizableGroup.isStrict_weightSpace
    (diagonalTorusCoordinateMap 1 R).hom.toCoalgHom f) (SplitTorus.weightCharacter fun _ ↦ n)).ge
      ⟨hr, hv⟩
  rw [torusWeightSpace] at hU
  rwa [hU, Submodule.map_bot, Submodule.mem_bot] at hv'

section Dual

variable {V : Type v} [AddCommMonoid V] [Module R V] [Comodule R (coordinateHopfAlgebra R 2) V]
  [Module.Finite R V] [Module.Projective R V]

attribute [local instance] Comodule.dual

/-- **Weights of functionals.** A linear functional on a representation of `SL₂` has weight `n`
exactly when it vanishes on the vectors of every weight other than `-n`. -/
theorem mem_torusWeightSpace_dual_iff {n : ℤ} {φ : Dual R V} :
    φ ∈ torusWeightSpace (R := R) (Dual R V) n ↔
      ∀ m, m ≠ -n → ∀ v ∈ torusWeightSpace (R := R) V m, φ v = 0 := by
  have hn : (SplitTorus.weightCharacter fun _ : ULift.{u} (Fin 1) ↦ n)⁻¹ =
      SplitTorus.weightCharacter fun _ ↦ -n := (SplitTorus.weightCharacter_neg _).symm
  rw [DiagonalizableGroup.mem_weightSpace_dual_iff, hn]
  refine ⟨fun h m hm ↦ h _ fun he ↦ hm (congrFun (SplitTorus.weightCharacter_injective he) ⟨0⟩),
    fun h y hy ↦ ?_⟩
  obtain ⟨m, rfl⟩ := exists_weightCharacter_eq y
  exact h m fun hm ↦ hy (hm ▸ rfl)

/-- **Duality negates the weights** of a representation of `SL₂`: the integer `n` is a weight of the
dual of `V` exactly when `-n` is a weight of `V`. -/
@[simp]
theorem torusWeightSpace_dual_eq_bot_iff {n : ℤ} :
    torusWeightSpace (R := R) (Dual R V) n = ⊥ ↔ torusWeightSpace (R := R) V (-n) = ⊥ := by
  rw [DiagonalizableGroup.weightSpace_dual_eq_bot_iff, ← SplitTorus.weightCharacter_neg]
  rfl

end Dual

end TauCeti.SpecialLinear
