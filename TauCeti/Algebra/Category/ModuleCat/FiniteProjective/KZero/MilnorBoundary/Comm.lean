/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Map
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary

/-!
# The Milnor boundary changes sign when the legs are swapped

Let `π₁ : A₁ →+* Q` and `π₂ : A₂ →+* Q` be ring homomorphisms, one of which is surjective. The
fibre products `D = A₁ ×_Q A₂` and `D' = A₂ ×_Q A₁` of the two orderings of the legs are identified
by the swap `RingHom.pullbackComm π₁ π₂ : D ≃+* D'`. Transported along this identification, the
boundary `δ : K₁(Q) → K₀(D)` of the Milnor square (`RingHom.milnorBoundary`) is the negative of
the boundary `δ' : K₁(Q) → K₀(D')` of the swapped square:

  `K₀(swap) (δ x) = -δ' x`.

On the class of `u ∈ GLₙ(Q)`, swapping the coordinates identifies the patched module
`M(u) = {(a, b) | u π₁(a) = π₂(b)}` of `D` with the patched module
`{(b, a) | u⁻¹ π₂(b) = π₁(a)}` of `u⁻¹` over `D'` (`RingHom.patchedSubgroupCommEquiv`), so
`K₀(swap) (δ [u]) = δ' [u⁻¹] = -δ' [u]`. The sign is therefore forced by the orientation
`u π₁(a) = π₂(b)` of the boundary, which is not symmetric in the two legs.

## Main results

* `TauCeti.KZero.map_pullbackComm_milnorBoundary`: `K₀(swap) (δ x) = -δ' x`.
* `TauCeti.KZero.map_pullbackComm_comp_milnorBoundary`: the same identity of homomorphisms
  `K₁(Q) → K₀(D')`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2
  (the projective modules `M(P₁, P₂, h)` over a fibre product) and Theorem 6.4 (the boundary
  `K₁(Q) → K₀(D)` of the Mayer–Vietoris sequence).
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, the
  Mayer–Vietoris paragraph before Theorem 2.9 (the boundary `∂ₙ(g) = [P] - [Rⁿ]`).
-/

public section

noncomputable section

open CategoryTheory RingHom

namespace TauCeti.KZero

universe u₁ u₂ v

variable {A₁ : Type u₁} {A₂ : Type u₂} {Q : Type v} [Ring A₁] [Ring A₂] [Ring Q]
  {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q}

/-- **The Milnor boundary changes sign when the legs are swapped.** Transported along the swap
`π₁.pullback π₂ ≃+* π₂.pullback π₁` of the fibre products, the boundary of the Milnor square with
legs `(π₁, π₂)` is the negative of the boundary of the square with legs `(π₂, π₁)`. -/
@[simp]
theorem map_pullbackComm_milnorBoundary (h : Function.Surjective π₁ ∨ Function.Surjective π₂)
    (x : Additive (AlgebraicK1 Q)) :
    map (π₁.pullbackComm π₂ : π₁.pullback π₂ →+* π₂.pullback π₁) (milnorBoundary π₁ π₂ h x) =
      -milnorBoundary π₂ π₁ h.symm x := by
  obtain ⟨k, u, hu⟩ := AlgebraicK1.exists_mk x.toMul
  obtain rfl : x = Additive.ofMul (AlgebraicK1.mk Q k u) := by rw [hu, ofMul_toMul]
  -- `M(u)` over `π₁.pullback π₂` is carried by the swap to `M(u⁻¹)` over `π₂.pullback π₁`.
  have hM : map (π₁.pullbackComm π₂ : π₁.pullback π₂ →+* π₂.pullback π₁)
      (SplitK0.of.{max u₁ u₂} (patchedFiniteProjective π₁ π₂ h u)) =
        SplitK0.of.{max u₁ u₂} (patchedFiniteProjective π₂ π₁ h.symm u⁻¹) := by
    apply map_of_linearEquiv
    rw [patchedFiniteProjective_obj, patchedFiniteProjective_obj]
    exact BalancedExtension.equivOfSemilinearEquiv (patchedSubgroupCommEquiv π₁ π₂ u)
  -- The sign: `-δ' [u] = δ' [u⁻¹]`, because `AlgebraicK1.mk` and `δ'` are homomorphisms.
  have hinv : -milnorBoundary π₂ π₁ h.symm (.ofMul (AlgebraicK1.mk Q k u)) =
      milnorBoundary π₂ π₁ h.symm (.ofMul (AlgebraicK1.mk Q k u⁻¹)) := by
    rw [map_inv, ofMul_inv, map_neg]
  rw [hinv]
  simp only [milnorBoundary_mk, map_sub, map_nsmul, hM, map_of_finiteProjectiveModulesRegular]

/-- **The Milnor boundary changes sign when the legs are swapped**, as an identity of
homomorphisms `K₁(Q) → K₀(π₂.pullback π₁)`. -/
theorem map_pullbackComm_comp_milnorBoundary
    (h : Function.Surjective π₁ ∨ Function.Surjective π₂) :
    (map (π₁.pullbackComm π₂ : π₁.pullback π₂ →+* π₂.pullback π₁)).comp
        (milnorBoundary π₁ π₂ h) = -milnorBoundary π₂ π₁ h.symm :=
  AddMonoidHom.ext (map_pullbackComm_milnorBoundary h)

end TauCeti.KZero
