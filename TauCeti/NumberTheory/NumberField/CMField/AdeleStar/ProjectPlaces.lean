/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

/-!
# Conjugation and projection onto conjugation-stable sets of places

Let `E` be a CM field and `S` a set of finite places of `E`. The set `S ∪ conj S` is stable under
complex conjugation, so its indicator `e_{S ∪ conj S}` is self-adjoint in the finite adeles. Hence
the projection `e_{S ∪ conj S}` of finite adelic vectors onto the places of `S ∪ conj S` is
self-adjoint for the form `(z, x) ↦ z* x = Σ_i conj z_i x_i`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.star_indicatorOne_union_preimage_conjPlace`: the indicator
  of `S ∪ conj S` is self-adjoint.
* `IsDedekindDomain.FiniteAdeleRing.star_dotProduct_projectPlaces`:
  `z* (e_{S ∪ conj S} x) = (e_{S ∪ conj S} z)* x`.
-/

public section

open IsDedekindDomain NumberField Matrix
open scoped NumberField.AdeleRing

namespace IsDedekindDomain.FiniteAdeleRing

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] (S : Set (HeightOneSpectrum (𝓞 E)))

/-- The indicator of `S ∪ conj S` is self-adjoint: `S ∪ conj S` is stable under conjugation. -/
theorem star_indicatorOne_union_preimage_conjPlace :
    star (indicatorOne (K := E) (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S)) =
      indicatorOne (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) := by
  rw [star_indicatorOne]
  congr 1
  ext w
  simp [HeightOneSpectrum.conjPlace_conjPlace, or_comm]

/-- `z* (e_{S ∪ conj S} x) = (e_{S ∪ conj S} z)* x`: the projection onto the places of the
conjugation-stable set `S ∪ conj S` is self-adjoint. -/
theorem star_dotProduct_projectPlaces {n : Type*} [Fintype n] (z x : n → 𝔸ᶠ[E]) :
    star z ⬝ᵥ projectPlaces (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) x =
      star (projectPlaces (S ∪ HeightOneSpectrum.conjPlace ⁻¹' S) z) ⬝ᵥ x := by
  simp only [projectPlaces_eq_smul, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul,
    star_mul, star_indicatorOne_union_preimage_conjPlace]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

end IsDedekindDomain.FiniteAdeleRing
