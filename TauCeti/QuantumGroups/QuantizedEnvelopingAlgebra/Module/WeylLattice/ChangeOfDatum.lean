/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.IntegralForm.Functoriality
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.ChangeOfDatum
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.WeylLattice.Basic

/-!
# The Weyl lattices under change of root datum

Let `φ : D → D'` be a morphism of Cartan data, with transpose `φ^* : X' → X` on weights, and let
`λ ∈ X'`. The map `V(φ^* λ) → V(λ)` of `Module/IrreducibleIntegrable/ChangeOfDatum.lean` carries the
lattice `V_A(φ^* λ)` onto `V_A(λ)`, so `V_A(φ^* λ)` is the restriction of `V_A(λ)` along
`U_A(D) → U_A(D')`. The weight `λ` need not be dominant, the map `φ^*` need not be injective or
surjective, and the parameter `v` can be a root of unity. The parameter is the image of the
invertible element `T` of `ℤ[T;T⁻¹]`, so it is never zero.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeWeightMapHom`: the map `V_A(φ^* λ) → V_A(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.weylLatticeWeightMapHom_bijective`: the map is bijective.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993,
  §3.1 and §3.5.
-/

public section

open LaurentPolynomial

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y X' Y' K : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [Field K] [DecidableEq ι] {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'}
  (φ : CartanDatum.Hom D D')

variable [Algebra ℤ[T;T⁻¹] K]

local notation "v" => laurentParameter K

open IrreducibleIntegrable

variable (K) in
/-- The map `V_A(φ^* λ) → V_A(λ)`, `x v_(φ^* λ) ↦ φ(x) v_λ`, of a morphism `φ : D → D'` of Cartan
data. -/
noncomputable def weylLatticeWeightMapHom (lam : X') :
    weylLattice D K (φ.weightMap lam) →ₗ[ℤ[T;T⁻¹]] weylLattice D' K lam :=
  ((weightMapHom φ v lam).restrictScalars ℤ[T;T⁻¹]).restrict
    (p := (weylLattice D K (φ.weightMap lam)).restrictScalars ℤ[T;T⁻¹])
    (q := (weylLattice D' K lam).restrictScalars ℤ[T;T⁻¹]) fun m hm => by
      obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff.mp hm
      rw [LinearMap.restrictScalars_apply, weightMapHom_smul, weightMapHom_highestVector]
      exact smul_mem_weylLattice (map_mem_integralForm φ hx) highestVector_mem_weylLattice

variable {lam : X'}

@[simp]
theorem coe_weylLatticeWeightMapHom (m : weylLattice D K (φ.weightMap lam)) :
    (weylLatticeWeightMapHom K φ lam m : IrreducibleIntegrable D' v lam) =
      weightMapHom φ v lam m :=
  (rfl)

/-- The map `V_A(φ^* λ) → V_A(λ)` sends the highest vector to the highest vector. -/
@[simp]
theorem weylLatticeWeightMapHom_highestVector :
    weylLatticeWeightMapHom K φ lam (weylLatticeHighestVector D K (φ.weightMap lam)) =
      weylLatticeHighestVector D' K lam :=
  Subtype.ext (by simp)

-- Not a `simp` lemma: on the left side, `simp` first tries general lemmas on scalar multiplication,
-- and their search for an action of `U_A(D)` on `V_A(λ)` times out.
/-- The map `V_A(φ^* λ) → V_A(λ)` carries the action of `x ∈ U_A(D)` to the action of `φ(x)`. -/
theorem weylLatticeWeightMapHom_smul (x : integralForm D K)
    (m : weylLattice D K (φ.weightMap lam)) :
    weylLatticeWeightMapHom K φ lam (x • m) =
      integralFormMap K φ x • weylLatticeWeightMapHom K φ lam m :=
  Subtype.ext (by simp [Subalgebra.smul_def])

/-- **`V_A(φ^* λ)` is the restriction of `V_A(λ)`** along `U_A(D) → U_A(D')`, for every weight `λ`
and every `v`. -/
theorem weylLatticeWeightMapHom_bijective :
    Function.Bijective (weylLatticeWeightMapHom K φ lam) := by
  refine ⟨fun m n h => Subtype.ext
    ((weightMapHom_bijective φ (laurentParameter_ne_zero K)).injective ?_), fun ⟨w, hw⟩ => ?_⟩
  · simpa using congrArg Subtype.val h
  -- The negative part of `U_A(D')` is contained in the image of `U_A(D)`.
  obtain ⟨x, hx, rfl⟩ := mem_weylLattice_iff_negative.mp hw
  have hle : integralFormNegative D' K ≤
      (integralForm D K).map ((map φ v).restrictScalars ℤ[T;T⁻¹]) :=
    integralFormNegative_le_iff.mpr fun i n =>
      ⟨_, quantumDividedPower_f_mem_integralForm i n, by
        simp [map_quantumDividedPower, φ.symmetrizer_eq]⟩
  obtain ⟨y, hy, rfl⟩ := hle hx
  exact ⟨⟨y • highestVector D v (φ.weightMap lam),
    smul_mem_weylLattice hy highestVector_mem_weylLattice⟩, Subtype.ext (by simp)⟩

end TauCeti.QuantizedEnvelopingAlgebra
