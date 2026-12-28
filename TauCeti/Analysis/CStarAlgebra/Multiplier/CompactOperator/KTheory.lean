/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.CompactOperatorKTheory
public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Corona.KTheory
import TauCeti.Analysis.CStarAlgebra.MinTensor.Multiplier
import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.KTheory
import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Nondegenerate

/-!
# The K-theory of stable multiplier algebras and of their coronas

Let `H` be an infinite-dimensional complex Hilbert space, `K = K(H)` its C⋆-algebra of compact
operators and `B` a C⋆-algebra on which `K` acts nondegenerately by multipliers, for instance
`B = A ⊗min K` for a C⋆-algebra `A`, unital or not. Then

`K₀(𝓜(ℂ, B)) = 0` and `K₁(𝓜(ℂ, B)) = 0`.

Indeed `𝓜(ℂ, B)` is the algebra of adjointable operators on `B` as a right Hilbert module over
itself, this module is the Hilbert direct sum of countably many copies of itself
(`NonUnitalStarAlgHom.IsMultiplierNondegenerate.nonempty_unitary_hilbertSum`), and the Eilenberg
swindle applies (`TauCeti.UnitizationKZero.subsingleton_adjointableMap`).

Hence both boundary maps of the corona extension `0 → B → 𝓜(ℂ, B) → 𝓜(ℂ, B) ⧸ B → 0` are
isomorphisms. For `B = A ⊗min K` and with stability of K-theory this gives

`K₁(𝓜(A ⊗ K) ⧸ A ⊗ K) ≅ K₀(A)` and `K₀(𝓜(A ⊗ K) ⧸ A ⊗ K) ≅ K₁(A)`.

The first isomorphism assigns to every invertible element of the corona algebra an index in `K₀(A)`.

## Main declarations

* `TauCeti.UnitizationKZero.subsingleton_multiplier`,
  `TauCeti.UnitizationKOne.subsingleton_multiplier`: vanishing for `𝓜(ℂ, B)`.
* `TauCeti.UnitizationKZero.subsingleton_multiplier_tensorCompact`,
  `TauCeti.UnitizationKOne.subsingleton_multiplier_tensorCompact`: vanishing for `𝓜(A ⊗ K)`.
* `TauCeti.CoronaAlgebra.indexEquiv`, `TauCeti.CoronaAlgebra.exponentialEquiv`: the boundary maps of
  the corona extension of `B` as isomorphisms.
* `TauCeti.CoronaAlgebra.tensorCompactIndexEquiv`,
  `TauCeti.CoronaAlgebra.tensorCompactExponentialEquiv`: the isomorphisms for `A ⊗min K`.
* `TauCeti.CoronaAlgebra.tensorCompactIndex`: the `K₀(A)`-valued index of the units of the corona
  algebra of `A ⊗min K`.

## References

* B. Blackadar, *K-Theory for Operator Algebras*, second edition, Cambridge University Press
  (1998), Proposition 12.2.1 and Corollary 12.2.3.
* J. Roe, *Lectures on K-Theory and Operator Algebras*, Proposition 12.15.
-/

public section

noncomputable section

open DoubleCentralizer TwoSidedIdeal.Quotient
open scoped MultiplierAlgebra

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B : Type*} [NonUnitalCStarAlgebra B] {ρ : compactOperatorIdeal ℂ H →⋆ₙₐ[ℂ] 𝓜(ℂ, B)}

/-! ### Vanishing for multiplier algebras -/

/-- **`K₀` of a stable multiplier algebra vanishes**: `K₀(𝓜(ℂ, B)) = 0` if the compact operators on
a zero or infinite-dimensional Hilbert space act nondegenerately on `B` by multipliers. -/
theorem UnitizationKZero.subsingleton_multiplier (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Subsingleton (UnitizationKZero ℂ 𝓜(ℂ, B)) := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  obtain ⟨U⟩ := hρ.nonempty_unitary_hilbertSum hH
  have := subsingleton_adjointableMap U
  exact (map_starAlgEquiv_bijective
    (AdjointableMap.multiplierMulOppositeStarAlgEquiv B)).surjective.subsingleton

/-- **`K₁` of a stable multiplier algebra vanishes**: `K₁(𝓜(ℂ, B)) = 0` if the compact operators on
a zero or infinite-dimensional Hilbert space act nondegenerately on `B` by multipliers. -/
theorem UnitizationKOne.subsingleton_multiplier (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Subsingleton (UnitizationKOne ℂ 𝓜(ℂ, B)) := by
  let := CStarAlgebra.spectralOrder B
  have := CStarAlgebra.spectralOrderedRing B
  obtain ⟨U⟩ := hρ.nonempty_unitary_hilbertSum hH
  have := subsingleton_adjointableMap U
  exact (map_starAlgEquiv_bijective
    (AdjointableMap.multiplierMulOppositeStarAlgEquiv B)).surjective.subsingleton

/-- **`K₀(𝓜(A ⊗ K(H))) = 0`** for every C⋆-algebra `A` and every zero or infinite-dimensional
Hilbert space `H`. -/
theorem UnitizationKZero.subsingleton_multiplier_tensorCompact (A : Type*) [NonUnitalCStarAlgebra A]
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Subsingleton (UnitizationKZero ℂ 𝓜(ℂ, MinTensorProduct A (compactOperatorIdeal ℂ H))) :=
  subsingleton_multiplier
    (MinTensorProduct.isMultiplierNondegenerate_includeRightMultiplier A _) hH

/-- **`K₁(𝓜(A ⊗ K(H))) = 0`** for every C⋆-algebra `A` and every zero or infinite-dimensional
Hilbert space `H`. -/
theorem UnitizationKOne.subsingleton_multiplier_tensorCompact (A : Type*) [NonUnitalCStarAlgebra A]
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Subsingleton (UnitizationKOne ℂ 𝓜(ℂ, MinTensorProduct A (compactOperatorIdeal ℂ H))) :=
  subsingleton_multiplier
    (MinTensorProduct.isMultiplierNondegenerate_includeRightMultiplier A _) hH

/-! ### The boundary isomorphisms of the corona extension -/

namespace CoronaAlgebra

/-- **The index isomorphism of the corona extension**: `K₁(𝓜(ℂ, B) ⧸ B) ≃+ K₀(B)` if the compact
operators on a zero or infinite-dimensional Hilbert space act nondegenerately on `B`. -/
def indexEquiv (hρ : ρ.IsMultiplierNondegenerate) (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    Additive (UnitizationKOne ℂ (CoronaAlgebra B)) ≃+ UnitizationKZero ℂ B :=
  have := UnitizationKZero.subsingleton_multiplier hρ hH
  have := UnitizationKOne.subsingleton_multiplier hρ hH
  UnitizationKOne.indexEquiv (coeHom (𝕜 := ℂ)) (mkStarAlgHom (coeTwoSidedIdeal ℂ B)) coe_injective
    (mkStarAlgHom_surjective _) (exact_coeHom_mkStarAlgHom B)

/-- The index isomorphism of the corona extension is its index map. -/
@[simp]
theorem indexEquiv_apply (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H)
    (x : Additive (UnitizationKOne ℂ (CoronaAlgebra B))) : indexEquiv hρ hH x = indexMap B x :=
  have := UnitizationKZero.subsingleton_multiplier hρ hH
  have := UnitizationKOne.subsingleton_multiplier hρ hH
  indexMap_def (B := B) ▸ UnitizationKOne.indexEquiv_apply _ _ _ x

/-- **The exponential isomorphism of the corona extension**: `K₀(𝓜(ℂ, B) ⧸ B) ≃+ K₁(B)` if the
compact operators on a zero or infinite-dimensional Hilbert space act nondegenerately on `B`. -/
def exponentialEquiv (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) :
    UnitizationKZero ℂ (CoronaAlgebra B) ≃+ Additive (UnitizationKOne ℂ B) :=
  have := UnitizationKZero.subsingleton_multiplier hρ hH
  have := UnitizationKOne.subsingleton_multiplier hρ hH
  UnitizationKZero.exponentialEquiv (coeHom (𝕜 := ℂ)) (mkStarAlgHom (coeTwoSidedIdeal ℂ B))
    coe_injective (mkStarAlgHom_surjective _) (exact_coeHom_mkStarAlgHom B)

/-- The exponential isomorphism of the corona extension is its exponential map. -/
@[simp]
theorem exponentialEquiv_apply (hρ : ρ.IsMultiplierNondegenerate)
    (hH : Subsingleton H ∨ ¬ FiniteDimensional ℂ H) (x : UnitizationKZero ℂ (CoronaAlgebra B)) :
    exponentialEquiv hρ hH x = exponentialMap B x :=
  have := UnitizationKZero.subsingleton_multiplier hρ hH
  have := UnitizationKOne.subsingleton_multiplier hρ hH
  exponentialMap_def (B := B) ▸ UnitizationKZero.exponentialEquiv_apply _ _ _ x

/-! ### The stabilization of a C⋆-algebra -/

variable {p q : compactOperatorIdeal ℂ H} (A : Type*) [NonUnitalCStarAlgebra A]

/-- **The `K₀(A)`-valued index.** For a C⋆-algebra `A`, unital or not, and an infinite-dimensional
Hilbert space `H`, the index map of the corona extension of `A ⊗ K(H)`, followed by the stability
isomorphism of a rank-one projection `p`, is an isomorphism from `K₁` of the corona algebra
`𝓜(A ⊗ K(H)) ⧸ A ⊗ K(H)` to `K₀(A)`. -/
def tensorCompactIndexEquiv (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1) :
    Additive (UnitizationKOne ℂ (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H)))) ≃+
      UnitizationKZero ℂ A :=
  (indexEquiv (MinTensorProduct.isMultiplierNondegenerate_includeRightMultiplier A _)
    (.inr hH)).trans
    (UnitizationKZero.compactEquiv A hp h1).symm

/-- The stability isomorphism `[e] ↦ [e ⊗ p]` sends the value of
`TauCeti.CoronaAlgebra.tensorCompactIndexEquiv` to the value of the index map. -/
@[simp]
theorem map_tmulProjection_tensorCompactIndexEquiv (hH : ¬ FiniteDimensional ℂ H)
    (hp : IsStarProjection p) (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (x : Additive (UnitizationKOne ℂ
      (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H))))) :
    UnitizationKZero.map (MinTensorProduct.tmulProjection hp)
      (tensorCompactIndexEquiv A hH hp h1 x) = indexMap _ x := by
  rw [← UnitizationKZero.compactEquiv_apply hp h1, tensorCompactIndexEquiv, AddEquiv.trans_apply,
    AddEquiv.apply_symm_apply, indexEquiv_apply]

/-- The isomorphism `TauCeti.CoronaAlgebra.tensorCompactIndexEquiv` does not depend on the
rank-one projection. -/
theorem tensorCompactIndexEquiv_eq (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hp1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (hq1 : Module.finrank ℂ (q : H →L[ℂ] H).range = 1) :
    tensorCompactIndexEquiv A hH hp hp1 = tensorCompactIndexEquiv A hH hq hq1 :=
  AddEquiv.ext fun x ↦ (UnitizationKZero.map_tmulProjection_compact_bijective hp hp1).injective <|
    (map_tmulProjection_tensorCompactIndexEquiv A hH hp hp1 x).trans <|
      (map_tmulProjection_tensorCompactIndexEquiv A hH hq hq1 x).symm.trans <|
        DFunLike.congr_fun (UnitizationKZero.map_tmulProjection_compact_eq hq hp hq1 hp1) _

/-- The **index in `K₀(A)` of an invertible element of the corona algebra** of `A ⊗ K(H)`, as a
homomorphism from the group of units. For `A = ℂ` the corona algebra is isomorphic to the Calkin
algebra of `H`, whose units are the classes of the Fredholm operators. -/
def tensorCompactIndex (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1) :
    Additive (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H)))ˣ →+
      UnitizationKZero ℂ A :=
  (tensorCompactIndexEquiv A hH hp h1).toAddMonoidHom.comp
    (MonoidHom.toAdditive (UnitizationKOne.ofUnits ℂ _))

/-- The index of an invertible corona element is the image of its class in `K₁`. -/
@[simp]
theorem tensorCompactIndex_ofMul (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (u : (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H)))ˣ) :
    tensorCompactIndex A hH hp h1 (.ofMul u) =
      tensorCompactIndexEquiv A hH hp h1 (.ofMul (UnitizationKOne.ofUnits ℂ _ u)) :=
  (rfl)

/-- The index `TauCeti.CoronaAlgebra.tensorCompactIndex` does not depend on the rank-one
projection. -/
theorem tensorCompactIndex_eq (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hp1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (hq1 : Module.finrank ℂ (q : H →L[ℂ] H).range = 1) :
    tensorCompactIndex A hH hp hp1 = tensorCompactIndex A hH hq hq1 :=
  AddMonoidHom.ext fun u ↦ by
    rw [← ofMul_toMul u, tensorCompactIndex_ofMul, tensorCompactIndex_ofMul,
      tensorCompactIndexEquiv_eq A hH hp hq hp1 hq1]

/-- The class in the corona algebra of an invertible multiplier has index zero. -/
theorem tensorCompactIndex_ofMul_map_mk_eq_zero (hH : ¬ FiniteDimensional ℂ H)
    (hp : IsStarProjection p) (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (u : 𝓜(ℂ, MinTensorProduct A (compactOperatorIdeal ℂ H))ˣ) :
    tensorCompactIndex A hH hp h1 (.ofMul (Units.map (mkUnitalStarAlgHom
      (coeTwoSidedIdeal ℂ (MinTensorProduct A (compactOperatorIdeal ℂ H)))) u)) = 0 := by
  refine (UnitizationKZero.map_tmulProjection_compact_bijective hp h1).injective ?_
  rw [map_zero, tensorCompactIndex_ofMul, map_tmulProjection_tensorCompactIndexEquiv,
    indexMap_ofUnits_map_mk_eq_zero]

/-- For a C⋆-algebra `A`, unital or not, and an infinite-dimensional Hilbert space `H`, the
exponential map of the corona extension of `A ⊗ K(H)`, followed by the stability isomorphism of a
rank-one projection `p`, is an isomorphism from `K₀` of the corona algebra
`𝓜(A ⊗ K(H)) ⧸ A ⊗ K(H)` to `K₁(A)`. -/
def tensorCompactExponentialEquiv (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1) :
    UnitizationKZero ℂ (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H))) ≃+
      Additive (UnitizationKOne ℂ A) :=
  (exponentialEquiv (MinTensorProduct.isMultiplierNondegenerate_includeRightMultiplier A _)
    (.inr hH)).trans
    (MulEquiv.toAdditive (UnitizationKOne.compactEquiv A hp h1)).symm

/-- The stability isomorphism `[u] ↦ [u ⊗ p]` sends the value of
`TauCeti.CoronaAlgebra.tensorCompactExponentialEquiv` to the value of the exponential map. -/
@[simp]
theorem map_tmulProjection_tensorCompactExponentialEquiv (hH : ¬ FiniteDimensional ℂ H)
    (hp : IsStarProjection p) (h1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (x : UnitizationKZero ℂ (CoronaAlgebra (MinTensorProduct A (compactOperatorIdeal ℂ H)))) :
    UnitizationKOne.map (MinTensorProduct.tmulProjection hp)
      (tensorCompactExponentialEquiv A hH hp h1 x).toMul = (exponentialMap _ x).toMul := by
  rw [← UnitizationKOne.compactEquiv_apply hp h1, tensorCompactExponentialEquiv,
    AddEquiv.trans_apply, exponentialEquiv_apply, MulEquiv.toAdditive_apply_symm_apply,
    toMul_ofMul, MulEquiv.apply_symm_apply]

/-- The isomorphism `TauCeti.CoronaAlgebra.tensorCompactExponentialEquiv` does not depend on the
rank-one projection. -/
theorem tensorCompactExponentialEquiv_eq (hH : ¬ FiniteDimensional ℂ H) (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hp1 : Module.finrank ℂ (p : H →L[ℂ] H).range = 1)
    (hq1 : Module.finrank ℂ (q : H →L[ℂ] H).range = 1) :
    tensorCompactExponentialEquiv A hH hp hp1 = tensorCompactExponentialEquiv A hH hq hq1 :=
  AddEquiv.ext fun x ↦ Additive.toMul.injective <|
    (UnitizationKOne.map_tmulProjection_compact_bijective hp hp1).injective <|
      (map_tmulProjection_tensorCompactExponentialEquiv A hH hp hp1 x).trans <|
        (map_tmulProjection_tensorCompactExponentialEquiv A hH hq hq1 x).symm.trans <|
          DFunLike.congr_fun (UnitizationKOne.map_tmulProjection_compact_eq hq hp hq1 hp1) _

end CoronaAlgebra

end TauCeti
