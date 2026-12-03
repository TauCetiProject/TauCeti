/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Bockstein
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedBroken
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology

/-!
# The integral Morse cup product under a change of coefficients

Let `f₀`, `f₁` and `f₂` be Morse functions on a compact boundaryless manifold `M`, with
pseudo-gradients `X₀`, `X₁` and `X₂` adapted to them and orientation data `𝔬₀`, `𝔬₁` and `𝔬₂` of
their unstable manifolds. The integral Morse cochains `C^n_M(f; R) = Hom_ℤ(CM_n(f; ℤ), R)`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainComplex`) carry the cup product
`TauCeti.IsAdaptedPseudoGradient.signedMorseCochainCupProduct`, which counts the Y-shaped flow
lines with signs, for every commutative ring `R`. A ring homomorphism `φ : R →+* S` acts on
cochains by postcomposition, `a ↦ φ ∘ a`, and induces the change of coefficients
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap` on Morse cohomology. This file shows
that the change of coefficients is a homomorphism for the cup product and preserves its unit. It
makes no orientability assumption on `M`.

* **The chain-map hypothesis.** The cup product descends to cohomology when the integral Morse
  diagonal `Δ` is a chain map for the Koszul differential, `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`. This
  holds over a ring exactly when the integer defects
  `TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalDefect` vanish in it, so it passes from `R`
  to `S` along `φ`
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`).
  In particular, along `Int.castRingHom`, if it holds over `ℤ` then it holds over every
  commutative ring.
* **Cochains.** The coefficients of the cup product are the integer signed counts of Y-flow lines,
  so `φ ∘ (a ∪ b) = (φ ∘ a) ∪ (φ ∘ b)` for integral cochains `a` and `b`
  (`TauCeti.IsAdaptedPseudoGradient.toIntLinearMap_comp_signedMorseCochainCupProduct`), and the
  unit cocycle, whose values are the signs `±1` of the orientations at the critical points of
  index `0`, is sent to the unit cocycle
  (`TauCeti.MorseOrientation.toIntLinearMap_comp_signedMorseCochainUnit`).
* **Cohomology.** Hence the change of coefficients carries the cup product of two classes with
  coefficients in `R` to the cup product of their images with coefficients in `S`
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct`)
  and the unit class to the unit class
  (`IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit`, in the namespace
  `TauCeti.IsAdaptedPseudoGradient`).

That the diagonal is a chain map, which needs the oriented ends of the one-dimensional spaces of
Y-flow lines, and that the boundaries square to zero, remain hypotheses, as in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`: the chain-map hypothesis on the
  diagonal passes along ring homomorphisms.
* `toIntLinearMap_comp_signedMorseCochainCupProduct`: change of coefficients is multiplicative on
  cochains.
* `signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct`: change of coefficients is
  multiplicative on cohomology.
* `IsMorseSmale.signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit`: it preserves the unit
  class.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2 (the cup product
  is natural for coefficient homomorphisms).
* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  [arXiv:1611.07916](https://arxiv.org/abs/1611.07916), §§1–5 (the cup product on Morse
  cohomology induced by the Y-shaped flow trees, and its unit).
-/

public section

universe u v

open CategoryTheory
open scoped ContDiff Manifold TensorProduct

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f₀ f₁ f₂ : M → ℝ} {X₀ X₁ X₂ : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

/-! ### The chain-map hypothesis on the diagonal -/

section Diagonal

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (hf₀ : IsMorse 𝓘(ℝ, E) f₀) (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R S : Type*} [CommRing R] [CommRing S]

/-- **The diagonal is a chain map after any change of coefficients.** If the integral Morse
diagonal with coefficients in `R` satisfies `Δ ∘ ∂₀ = (∂₁ ⊗ 1 + ε₁ ⊗ ∂₂) ∘ Δ`, for the Koszul sign
`ε₁ : q ↦ (-1) ^ ind q • q`, then so does the diagonal with coefficients in `S`, for any ring
homomorphism `φ : R →+* S`: both identities say that the integer defects
`signedMorseDiagonalDefect` vanish, in `R` and in `S`. Along `Int.castRingHom`, the identity over
`ℤ` gives it over every commutative ring. -/
theorem signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom (φ : R →+* S)
    (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R) :
    hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S ∘ₗ
        hX₀.signedMorseBoundary 𝔬₀ hf₀ S =
      ((hX₁.signedMorseBoundary 𝔬₁ hf₁ S).rTensor _ +
          TensorProduct.map
            (Finsupp.signEquiv (A := S) S fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
              (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
            (hX₂.signedMorseBoundary 𝔬₂ hf₂ S)) ∘ₗ
        hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S := by
  rw [signedMorseDiagonalMap_comp_signedMorseBoundary_eq_iff_signedMorseDiagonalDefect hf₀ hf₁
    hf₂] at hΔ ⊢
  intro p q r
  rw [← map_intCast φ, hΔ p q r, map_zero]

end Diagonal

/-! ### The cup product of cochains -/

section Cochain

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  (hf₁ : IsMorse 𝓘(ℝ, E) f₁) (hf₂ : IsMorse 𝓘(ℝ, E) f₂)
  {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)

/-- **Change of coefficients is multiplicative on Morse cochains.** For a ring homomorphism
`φ : R →+* S` and integral Morse cochains `a` of degree `i` of `f₁` and `b` of degree `j` of `f₂`
with coefficients in `R`, the cochain `φ ∘ (a ∪ b)` is the cup product `(φ ∘ a) ∪ (φ ∘ b)` with
coefficients in `S`. -/
theorem toIntLinearMap_comp_signedMorseCochainCupProduct {i j n : ℕ} (hn : i + j = n)
    (a : ({q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i} →₀ ℤ) →ₗ[ℤ] R)
    (b : ({r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j} →₀ ℤ) →ₗ[ℤ] R) :
    φ.toAddMonoidHom.toIntLinearMap ∘ₗ
        hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R i j n hn a b =
      hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S i j n hn
        (φ.toAddMonoidHom.toIntLinearMap ∘ₗ a) (φ.toAddMonoidHom.toIntLinearMap ∘ₗ b) := by
  have := hf₁.finite_criticalPoints.to_subtype
  have := hf₂.finite_criticalPoints.to_subtype
  let := Fintype.ofFinite {q : criticalPoints 𝓘(ℝ, E) f₁ // manifoldMorseIndex 𝓘(ℝ, E) f₁ q = i}
  let := Fintype.ofFinite {r : criticalPoints 𝓘(ℝ, E) f₂ // manifoldMorseIndex 𝓘(ℝ, E) f₂ r = j}
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  -- Both sides are sums of the integer signed counts of Y-flow lines times products of values.
  simp [signedMorseCochainCupProduct_single]

end Cochain

end IsAdaptedPseudoGradient

/-! ### The unit cocycle -/

namespace MorseOrientation

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- **Change of coefficients preserves the unit cocycle.** For a ring homomorphism `φ : R →+* S`,
the unit cocycle with coefficients in `R`, composed with `φ`, is the unit cocycle with coefficients
in `S`: both take at each critical point of index `0` its augmentation sign `±1`. -/
-- Not `@[simp]`: `simp` rewrites `φ.toAddMonoidHom` to the coercion of `φ`, the form in which the
-- change of coefficients `signedMorseCochainComplexCoeffMap` is stated.
theorem toIntLinearMap_comp_signedMorseCochainUnit {f : M → ℝ}
    {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} (𝔬 : MorseOrientation f X) {R S : Type*} [CommRing R]
    [CommRing S] (φ : R →+* S) :
    φ.toAddMonoidHom.toIntLinearMap ∘ₗ 𝔬.signedMorseCochainUnit R = 𝔬.signedMorseCochainUnit S :=
  Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring (by simp)

end MorseOrientation

namespace IsAdaptedPseudoGradient

/-! ### Cohomology -/

section Cohomology

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  {𝔬 : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R S : Type v} [CommRing R] [CommRing S]

/-- For a cocycle `z` of the integral Morse cochain complex with coefficients in `R` and a ring
homomorphism `φ : R →+* S`, the cochain `φ ∘ z` is a cocycle with coefficients in `S`. -/
private theorem exists_iCycles_eq_toIntLinearMap_comp_iCycles
    (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0) (φ : R →+* S)
    {n : ℕ} (z : (hX.signedMorseCochainComplex 𝔬 hf R hsq).cycles n) :
    ∃ z' : (hX.signedMorseCochainComplex 𝔬 hf S hsq).cycles n,
      (hX.signedMorseCochainComplex 𝔬 hf S hsq).iCycles n z' =
        φ.toAddMonoidHom.toIntLinearMap ∘ₗ
          (hX.signedMorseCochainComplex 𝔬 hf R hsq).iCycles n z := by
  -- The coboundary of `φ ∘ z` is `φ ∘ z ∘ ∂ = φ ∘ δz = 0`.
  have h0 := (signedMorseCochainComplex_d_apply hsq n _).symm.trans
    ((hX.signedMorseCochainComplex 𝔬 hf R hsq).moduleCat_d_iCycles_apply n (n + 1) z)
  exact ⟨_, HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ (n + 1) (by simp)
    ((signedMorseCochainComplex_d_apply hsq n _).trans
      (LinearMap.ext fun c ↦ (congrArg φ (LinearMap.congr_fun h0 c)).trans (map_zero φ)))⟩

end Cohomology

section CupProduct

variable {hX₀ : IsAdaptedPseudoGradient f₀ X₀} {hX₁ : IsAdaptedPseudoGradient f₁ X₁}
  {hX₂ : IsAdaptedPseudoGradient f₂ X₂} {𝔬₀ : MorseOrientation f₀ X₀}
  {𝔬₁ : MorseOrientation f₁ X₁} {𝔬₂ : MorseOrientation f₂ X₂}
  {hf₀ : IsMorse 𝓘(ℝ, E) f₀} {hf₁ : IsMorse 𝓘(ℝ, E) f₁} {hf₂ : IsMorse 𝓘(ℝ, E) f₂}
  {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
  (hΔ : hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R ∘ₗ
      hX₀.signedMorseBoundary 𝔬₀ hf₀ R =
    ((hX₁.signedMorseBoundary 𝔬₁ hf₁ R).rTensor _ +
        TensorProduct.map
          (Finsupp.signEquiv (A := R) R fun q : criticalPoints 𝓘(ℝ, E) f₁ ↦
            (-1) ^ manifoldMorseIndex 𝓘(ℝ, E) f₁ q).toLinearMap
          (hX₂.signedMorseBoundary 𝔬₂ hf₂ R)) ∘ₗ
      hX₀.signedMorseDiagonalMap hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
  (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ ℤ = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ ℤ = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ ℤ = 0)

/-- **Change of coefficients is multiplicative on Morse cohomology.** For a ring homomorphism
`φ : R →+* S`, the change of coefficients `H^*_M(f; R) → H^*_M(f; S)` carries the integral Morse cup
product of two classes with coefficients in `R` to the cup product of their images with
coefficients in `S`. The cup product with coefficients in `S` is taken for the chain-map identity of
the diagonal transported along `φ`
(`signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom`). -/
theorem signedMorseCohomologyCoeffMap_signedMorseCohomologyCupProduct {i j n : ℕ} (hn : i + j = n)
    (x : (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).homology i)
    (y : (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).homology j) :
    hX₀.signedMorseCohomologyCoeffMap 𝔬₀ hf₀ hsq₀ φ n
        (signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ R hΔ hsq₀ hsq₁ hsq₂
          i j n hn x y) =
      signedMorseCohomologyCupProduct hX₀ hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₀ hf₁ hf₂ S
        (signedMorseDiagonalMap_comp_signedMorseBoundary_of_ringHom hf₀ hf₁ hf₂ φ hΔ) hsq₀ hsq₁
        hsq₂ i j n hn (hX₁.signedMorseCohomologyCoeffMap 𝔬₁ hf₁ hsq₁ φ i x)
        (hX₂.signedMorseCohomologyCoeffMap 𝔬₂ hf₂ hsq₂ φ j y) := by
  obtain ⟨a, rfl⟩ :=
    (hX₁.signedMorseCochainComplex 𝔬₁ hf₁ R hsq₁).moduleCat_homologyπ_surjective i x
  obtain ⟨b, rfl⟩ :=
    (hX₂.signedMorseCochainComplex 𝔬₂ hf₂ R hsq₂).moduleCat_homologyπ_surjective j y
  -- The cocycles `φ ∘ a` and `φ ∘ b` with coefficients in `S`.
  obtain ⟨a', ha'⟩ := exists_iCycles_eq_toIntLinearMap_comp_iCycles hsq₁ φ a
  obtain ⟨b', hb'⟩ := exists_iCycles_eq_toIntLinearMap_comp_iCycles hsq₂ φ b
  rw [signedMorseCohomologyCoeffMap_homologyπ hsq₁ φ a a' ha',
    signedMorseCohomologyCoeffMap_homologyπ hsq₂ φ b b' hb',
    signedMorseCohomologyCupProduct_homologyπ, signedMorseCohomologyCupProduct_homologyπ]
  -- The cocycle `φ ∘ (a ∪ b)` is the cup product of `φ ∘ a` and `φ ∘ b`.
  refine signedMorseCohomologyCoeffMap_homologyπ hsq₀ φ _ _ ?_
  have hab := CochainComplex.iCycles_moduleCatCyclesMap₂
    (K₀ := hX₀.signedMorseCochainComplex 𝔬₀ hf₀ R hsq₀)
    (hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ R)
    (fun _ _ _ hn a b ↦
      signedMorseCochainComplex_d_signedMorseCochainCupProduct hΔ hsq₀ hsq₁ hsq₂ hn a b)
    i j n hn a b
  exact (CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ i j n hn a' b').trans
    ((congrArg₂ (fun x y ↦ hX₀.signedMorseCochainCupProduct hX₁ hX₂ 𝔬₀ 𝔬₁ 𝔬₂ hf₁ hf₂ S i j n hn x y)
      ha' hb').trans
      ((toIntLinearMap_comp_signedMorseCochainCupProduct hf₁ hf₂ φ hn _ _).symm.trans
        (congrArg (φ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hab.symm)))

end CupProduct

/-! ### The unit class -/

namespace IsMorseSmale

variable {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x} {hX : IsAdaptedPseudoGradient f X}
  (h : hX.IsMorseSmale) {𝔬 : MorseOrientation f X} {hf : IsMorse 𝓘(ℝ, E) f}
  {R S : Type v} [CommRing R] [CommRing S] (φ : R →+* S)
  (hsq : hX.signedMorseBoundary 𝔬 hf ℤ ∘ₗ hX.signedMorseBoundary 𝔬 hf ℤ = 0)

/-- **Change of coefficients preserves the unit class**: for a ring homomorphism `φ : R →+* S`, the
change of coefficients `H⁰_M(f; R) → H⁰_M(f; S)` sends the unit class with coefficients in `R` to
the unit class with coefficients in `S`. -/
@[simp]
theorem signedMorseCohomologyCoeffMap_signedMorseCohomologyUnit :
    hX.signedMorseCohomologyCoeffMap 𝔬 hf hsq φ 0 (h.signedMorseCohomologyUnit 𝔬 hf R hsq) =
      h.signedMorseCohomologyUnit 𝔬 hf S hsq := by
  rw [signedMorseCohomologyUnit_def, signedMorseCohomologyUnit_def]
  refine signedMorseCohomologyCoeffMap_homologyπ hsq φ _ _ ?_
  -- The unit cocycles are elements of the terms of the complexes only by definition, so the
  -- underlying elements of the cycles are rewritten through `congrArg` rather than `rw`.
  have hR := HomologicalComplex.iCycles_moduleCatCyclesMk
    (hX.signedMorseCochainComplex 𝔬 hf R hsq) 0 (𝔬.signedMorseCochainUnit R) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf R hsq)
  have hS := HomologicalComplex.iCycles_moduleCatCyclesMk
    (hX.signedMorseCochainComplex 𝔬 hf S hsq) 0 (𝔬.signedMorseCochainUnit S) 1 (by simp)
    (h.signedMorseCochainComplex_d_signedMorseCochainUnit 𝔬 hf S hsq)
  exact hS.trans ((𝔬.toIntLinearMap_comp_signedMorseCochainUnit φ).symm.trans
    (congrArg (φ.toAddMonoidHom.toIntLinearMap ∘ₗ ·) hR.symm))

end IsMorseSmale

end IsAdaptedPseudoGradient

end TauCeti
