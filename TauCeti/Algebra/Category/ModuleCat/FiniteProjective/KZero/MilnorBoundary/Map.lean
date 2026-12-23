/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Exact

/-!
# Naturality of the Milnor boundary, and products of squares

Let `π₁ : A₁ →+* Q ←+* A₂ : π₂` and `π₁' : A₁' →+* Q' ←+* A₂' : π₂'` be two pairs of ring
homomorphisms, each with a surjective leg, and let `D` and `D'` be their fibre products. Ring
homomorphisms `φ₁ : A₁ →+* A₁'`, `φ₂ : A₂ →+* A₂'` and `ψ : Q →+* Q'` commuting with the legs
induce a homomorphism `D →+* D'` (`RingHom.pullbackMap`), and the square

```text
K₁(Q)  ──δ──▶  K₀(D)
  │              │
K₁(ψ)            │
  ▼              ▼
K₁(Q') ──δ'─▶  K₀(D')
```

of Milnor boundaries (`RingHom.milnorBoundary`) commutes. In terms of matrices, changes of basis
over `A₁` and `A₂` with transition `diag(u,u⁻¹)` are mapped to changes of basis over `A₁'` and
`A₂'` with transition `diag(ψ(u),ψ(u)⁻¹)`, so the idempotent that represents `δ([u])` is mapped to
the one that represents `δ'([ψ(u)])`.

Applied to the projections of a product of two squares, this shows that the boundary of the
product square is the pair of the two boundaries, under the product decompositions of `K₁` and
`K₀`.

## Main results

* `TauCeti.KZero.map_pullbackMap_milnorBoundary`: naturality of the boundary in morphisms of
  squares.
* `TauCeti.KZero.prodEquiv_map_pullbackProdMapEquiv_milnorBoundary`: the boundary of a product of
  two squares is the pair of their boundaries.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–4.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Chapter II, §2, the
  Mayer–Vietoris paragraph before Theorem 2.9, and Chapter III, Theorem 2.6.
-/

public section

noncomputable section

open RingHom TauCeti.IdempotentMonoid

namespace TauCeti.KZero

universe u₁ u₂ v v'

variable {A₁ A₁' : Type u₁} {A₂ A₂' : Type u₂} {Q : Type v} {Q' : Type v'}
  [Ring A₁] [Ring A₂] [Ring Q] [Ring A₁'] [Ring A₂'] [Ring Q']

section Naturality

variable {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} {π₁' : A₁' →+* Q'} {π₂' : A₂' →+* Q'}

/-- **Naturality of the Milnor boundary.** For a morphism `(φ₁, φ₂, ψ)` between two squares, each
with a surjective leg, the induced map of `K₀` of the fibre products carries the boundary of `x` to
the boundary of the image of `x` under `K₁(ψ)`. -/
theorem map_pullbackMap_milnorBoundary (h : Function.Surjective π₁ ∨ Function.Surjective π₂)
    (h' : Function.Surjective π₁' ∨ Function.Surjective π₂') (φ₁ : A₁ →+* A₁') (φ₂ : A₂ →+* A₂')
    (ψ : Q →+* Q') (h₁ : π₁'.comp φ₁ = ψ.comp π₁) (h₂ : π₂'.comp φ₂ = ψ.comp π₂)
    (x : AlgebraicK1 Q) :
    map (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂) (milnorBoundary π₁ π₂ h (Additive.ofMul x)) =
      milnorBoundary π₁' π₂' h' (Additive.ofMul (AlgebraicK1.map ψ x)) := by
  obtain ⟨k, u, rfl⟩ := AlgebraicK1.exists_mk x
  rw [← AlgebraicK1.mkOfFintype_fin]
  -- Represent both boundaries by the Milnor idempotents of `X`, `Y` and of their images.
  obtain ⟨X, Y, hXY⟩ := exists_unitsMap_eq_mul_fromBlocksGL_inv h u
  rw [AlgebraicK1.map_mkOfFintype, milnorBoundary_mkOfFintype_eq_sub h hXY,
    milnorBoundary_mkOfFintype_eq_sub h' (unitsMap_eq_mul_fromBlocksGL_map φ₁ φ₂ ψ h₁ h₂ hXY),
    map_sub]
  simp only [← kZeroEquiv_of, map_kZeroEquiv_of_mk, milnorIdempotent_map_pullbackMap,
    Matrix.map_one _ (map_zero _) (map_one _)]

/-- **Naturality of the Milnor boundary**, as an identity of homomorphisms
`K₁(Q) → K₀(π₁'.pullback π₂')`. -/
theorem map_pullbackMap_comp_milnorBoundary (h : Function.Surjective π₁ ∨ Function.Surjective π₂)
    (h' : Function.Surjective π₁' ∨ Function.Surjective π₂') (φ₁ : A₁ →+* A₁') (φ₂ : A₂ →+* A₂')
    (ψ : Q →+* Q') (h₁ : π₁'.comp φ₁ = ψ.comp π₁) (h₂ : π₂'.comp φ₂ = ψ.comp π₂) :
    (map (π₁.pullbackMap π₂ π₁' π₂' φ₁ φ₂ ψ h₁ h₂)).comp (milnorBoundary π₁ π₂ h) =
      (milnorBoundary π₁' π₂' h').comp (AlgebraicK1.map ψ).toAdditive :=
  AddMonoidHom.ext fun x ↦ map_pullbackMap_milnorBoundary h h' φ₁ φ₂ ψ h₁ h₂ x.toMul

end Naturality

section Prod

variable {π₁ : A₁ →+* Q} {π₂ : A₂ →+* Q} {ρ₁ : A₁' →+* Q'} {ρ₂ : A₂' →+* Q'}

/-- **The Milnor boundary commutes with products of squares.** Identify the fibre product of the
square with legs `π₁ × ρ₁` and `π₂ × ρ₂` with the product of the fibre products of the two squares.
Then the two components of the boundary of `x : K₁(Q × Q')` are the boundaries of the two
components of `x`. -/
theorem prodEquiv_map_pullbackProdMapEquiv_milnorBoundary
    (h : Function.Surjective (π₁.prodMap ρ₁) ∨ Function.Surjective (π₂.prodMap ρ₂))
    (x : AlgebraicK1 (Q × Q')) :
    prodEquiv (π₁.pullback π₂) (ρ₁.pullback ρ₂)
        (map (π₁.pullbackProdMapEquiv π₂ ρ₁ ρ₂ :
            (π₁.prodMap ρ₁).pullback (π₂.prodMap ρ₂) →+* π₁.pullback π₂ × ρ₁.pullback ρ₂)
          (milnorBoundary (π₁.prodMap ρ₁) (π₂.prodMap ρ₂) h (Additive.ofMul x))) =
      (milnorBoundary π₁ π₂
          (h.imp (fun h ↦ (Prod.map_surjective.1 h).1) fun h ↦ (Prod.map_surjective.1 h).1)
          (Additive.ofMul (AlgebraicK1.map (RingHom.fst Q Q') x)),
        milnorBoundary ρ₁ ρ₂
          (h.imp (fun h ↦ (Prod.map_surjective.1 h).2) fun h ↦ (Prod.map_surjective.1 h).2)
          (Additive.ofMul (AlgebraicK1.map (RingHom.snd Q Q') x))) := by
  ext
  · rw [prodEquiv_apply_fst, map_map, fst_comp_pullbackProdMapEquiv,
      map_pullbackMap_milnorBoundary]
  · rw [prodEquiv_apply_snd, map_map, snd_comp_pullbackProdMapEquiv,
      map_pullbackMap_milnorBoundary]

end Prod

end TauCeti.KZero
