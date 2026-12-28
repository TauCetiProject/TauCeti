/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Weight.Spectrum
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Real weights in extensions and direct sums

The weights of an endomorphism are the union of those on a stable submodule and its
quotient. Thus one can test real purity on the two pieces even when the extension does
not split. We use the characteristic roots visible in any field `Ω` with a complex
embedding. Take a splitting field to test all eigenvalues.

See P. Deligne, *La conjecture de Weil. II*, §1.2, Stabilités (1.2.5)(i).
-/

public section

open Module Polynomial

namespace TauCeti

variable {K V Ω : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V]
  [Module.Finite K V] [Field Ω] [Algebra K Ω] {ι : Ω →+* ℂ} {q β : ℝ} {F : End K V}

section

variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module K V₁] [Module.Free K V₁] [Module.Finite K V₁]
  [AddCommGroup V₂] [Module K V₂] [Module.Free K V₂] [Module.Finite K V₂]
  {F₁ : End K V₁} {F₂ : End K V₂}

/-- A factorization of the characteristic polynomial gives a union of real weight sets. -/
theorem iotaWeights_eq_union_of_charpoly_eq_mul (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    ι.iotaWeights q F = ι.iotaWeights q F₁ ∪ ι.iotaWeights q F₂ := by
  simp only [iotaWeights_def, h, aroots_def, Polynomial.map_mul,
    roots_mul (mul_ne_zero (F₁.charpoly_monic.map _).ne_zero (F₂.charpoly_monic.map _).ne_zero),
    Multiset.map_add, Multiset.toFinset_add]

/-- Real purity of the characteristic roots can be tested on both factors separately. -/
theorem forall_isIotaPure_aroots_charpoly_iff_of_charpoly_eq_mul
    (h : F.charpoly = F₁.charpoly * F₂.charpoly) :
    (∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q β α) ↔
      (∀ α ∈ F₁.charpoly.aroots Ω, IsIotaPure ι q β α) ∧
      (∀ α ∈ F₂.charpoly.aroots Ω, IsIotaPure ι q β α) := by
  simp only [LinearMap.mem_aroots_charpoly_iff]
  simp only [h, _root_.map_mul, mul_eq_zero, or_imp, forall_and]

/-- The real weights of a direct sum are the union of the weights of its summands. -/
@[simp]
theorem iotaWeights_prodMap :
    ι.iotaWeights q (F₁.prodMap F₂) = ι.iotaWeights q F₁ ∪ ι.iotaWeights q F₂ :=
  iotaWeights_eq_union_of_charpoly_eq_mul (LinearMap.charpoly_prodMap F₁ F₂)

/-- All characteristic roots of a direct sum in `Ω` are `ι`-pure of weight `β` exactly when
the same holds for both summands. -/
theorem forall_isIotaPure_aroots_charpoly_prodMap_iff :
    (∀ α ∈ (F₁.prodMap F₂).charpoly.aroots Ω, IsIotaPure ι q β α) ↔
      (∀ α ∈ F₁.charpoly.aroots Ω, IsIotaPure ι q β α) ∧
      (∀ α ∈ F₂.charpoly.aroots Ω, IsIotaPure ι q β α) :=
  forall_isIotaPure_aroots_charpoly_iff_of_charpoly_eq_mul (LinearMap.charpoly_prodMap F₁ F₂)

end

variable (W : Submodule K V) [Module.Free K W] [Module.Finite K W]
  [Module.Free K (V ⧸ W)] [Module.Finite K (V ⧸ W)] (hW : W ≤ W.comap F)

/-- The real weights of `F` are the union of those on a stable submodule and its quotient. -/
theorem _root_.Submodule.iotaWeights_eq_union :
    ι.iotaWeights q F = ι.iotaWeights q (F.restrict hW) ∪ ι.iotaWeights q (W.mapQ W F hW) :=
  iotaWeights_eq_union_of_charpoly_eq_mul
    (LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W F hW)

/-- Real purity of weight `β` is equivalent to purity of the same weight on a stable
submodule and its quotient. -/
theorem _root_.Submodule.forall_isIotaPure_aroots_charpoly_iff_restrict_and_mapQ :
    (∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q β α) ↔
      (∀ α ∈ (F.restrict hW).charpoly.aroots Ω, IsIotaPure ι q β α) ∧
      (∀ α ∈ (W.mapQ W F hW).charpoly.aroots Ω, IsIotaPure ι q β α) :=
  forall_isIotaPure_aroots_charpoly_iff_of_charpoly_eq_mul
    (LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ W F hW)

/- For an invertible action, both induced actions are again invertible. -/
example (hF : IsUnit F) : IsUnit (F.restrict hW) ∧ IsUnit (W.mapQ W F hW) := by
  rw [LinearMap.isUnit_iff_isUnit_det, LinearMap.det_eq_det_mul_det W F hW,
    IsUnit.mul_iff] at hF
  simpa only [LinearMap.isUnit_iff_isUnit_det] using hF

end TauCeti
