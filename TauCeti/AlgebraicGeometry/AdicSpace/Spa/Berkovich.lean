/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum

import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum.ResidueField

/-!
# The map from the Berkovich spectrum to the adic spectrum

Let `A` be a seminormed commutative ring and `A⁺` a subring. A point of the Berkovich spectrum
`M(A)` that is at most one on `A⁺` is a continuous valuation, and so gives a point of `Spa(A, A⁺)`.
If every point of `M(A)` is at most one on `A⁺`, this defines a map `M(A) → Spa(A, A⁺)` of sets. If
`A` has a pseudouniformiser, `A⁺` can be any subring of `A°`, by
`TauCeti.Spectrum.apply_le_one_of_isPowerBounded`.

The map forgets the scale of the values. It is injective if some unit of `A` has the same value
`c < 1` at every point of `M(A)`.

## Main definitions

* `TauCeti.Spectrum.toSpa`: the point of `Spa(A, A⁺)` given by a point of `M(A)`.

## Main results

* `TauCeti.Spectrum.vle_toSpa`: the valuation of `x.toSpa hx` compares elements by their values at
  `x`.
* `TauCeti.Spectrum.spaComap_toSpa`: `toSpa` commutes with pullback along a bounded ring map.
* `TauCeti.Spectrum.eq_of_toSpa_eq`, `TauCeti.Spectrum.toSpa_injective`: two points at which a unit
  has the same value `c < 1` are equal if they give the same point of `Spa(A, A⁺)`.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, arXiv:1301.0792v5 (2015),
  Definition 2.4.6.
-/

public section

namespace TauCeti.Spectrum

variable {A : Type*} [SeminormedCommRing A] {Aplus : Subring A}

/-- The point of `Spa(A, A⁺)` given by a point `x` of `M(A)` that is at most one on `A⁺`. It is the
pullback of the norm of the completed residue field at `x`. -/
noncomputable def toSpa (x : Spectrum A) (hx : ∀ a ∈ Aplus, x a ≤ 1) :
    ValuationSpectrum.spa Aplus :=
  haveI := x.toMulRingSeminorm.isUltrametricDist_residueField_of_forall_natCast_le_one
    fun n ↦ hx n (natCast_mem Aplus n)
  ValuationSpectrum.spaComap x.toMulRingSeminorm.residueMap x.isBounded_residueMap.continuous
    Aplus (Huber.powerBoundedSubring x.toMulRingSeminorm.ResidueField)
    (fun a ha ↦ by
      rw [Huber.mem_powerBoundedSubring, Huber.isPowerBounded_iff_norm_le_one,
        MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]
      exact hx a ha)
    (ValuationSpectrum.normSpaPoint x.toMulRingSeminorm.ResidueField)

/-- The valuation of `x.toSpa hx` compares two elements by their values at `x`. -/
@[simp]
theorem vle_toSpa (x : Spectrum A) (hx : ∀ a ∈ Aplus, x a ≤ 1) (a b : A) :
    (x.toSpa hx).val.toValuativeRel.vle a b ↔ x a ≤ x b := by
  have := x.toMulRingSeminorm.isUltrametricDist_residueField_of_forall_natCast_le_one
    fun n ↦ hx n (natCast_mem Aplus n)
  rw [toSpa, ValuationSpectrum.spaComap_val, ValuationSpectrum.comap_vle,
    ValuationSpectrum.vle_iff_norm_le_of_mem_spa (ValuationSpectrum.normSpaPoint _).property]
  simp only [MulRingSeminorm.norm_residueMap, coe_toMulRingSeminorm]

/-- `toSpa` commutes with pullback along a bounded ring map that preserves the plus subrings. For
the identity map this compares `toSpa` for two plus subrings `A⁺ ⊆ B⁺` of the same ring. -/
@[simp]
theorem spaComap_toSpa {B : Type*} [SeminormedCommRing B] {Bplus : Subring B} (f : A →+* B)
    (hf : f.IsBounded) (hplus : ∀ a ∈ Aplus, f a ∈ Bplus) (x : Spectrum B)
    (hx : ∀ b ∈ Bplus, x b ≤ 1) :
    ValuationSpectrum.spaComap f hf.continuous Aplus Bplus hplus (x.toSpa hx) =
      (comap f hf x).toSpa fun a ha ↦ (comap_apply f hf x a).trans_le (hx _ (hplus a ha)) :=
  Subtype.ext <| ValuationSpectrum.ext' fun a b ↦ by
    rw [ValuationSpectrum.spaComap_val, ValuationSpectrum.comap_vle, vle_toSpa, vle_toSpa,
      comap_apply, comap_apply]

/-- Two points of `M(A)` at which a unit has the same value `c < 1` are equal if they give the same
point of `Spa(A, A⁺)`. -/
theorem eq_of_toSpa_eq {u : A} {c : ℝ} (hu : IsUnit u) (hc : c < 1) {x y : Spectrum A}
    (hxu : x u = c) (hyu : y u = c) {hx : ∀ a ∈ Aplus, x a ≤ 1} {hy : ∀ a ∈ Aplus, y a ≤ 1}
    (h : x.toSpa hx = y.toSpa hy) : x = y := by
  have hle (a b : A) : x a ≤ x b ↔ y a ≤ y b := by rw [← vle_toSpa x hx, h, vle_toSpa]
  refine ext fun a ↦ le_antisymm (not_lt.mp fun hlt ↦ ?_) (not_lt.mp fun hlt ↦ ?_)
  · obtain ⟨b, v, -, hb, hv⟩ :=
      MulRingSeminorm.exists_isUnit_apply_lt_apply_lt hu hc hyu hxu hlt
    exact hv.not_ge ((hle b v).mpr hb.le)
  · obtain ⟨b, v, -, hb, hv⟩ :=
      MulRingSeminorm.exists_isUnit_apply_lt_apply_lt hu hc hxu hyu hlt
    exact hv.not_ge ((hle b v).mp hb.le)

/-- If a unit has the same value `c < 1` at every point of `M(A)`, the map `M(A) → Spa(A, A⁺)` is
injective. -/
theorem toSpa_injective {u : A} {c : ℝ} (hu : IsUnit u) (hc : c < 1)
    (huc : ∀ x : Spectrum A, x u = c) (h : ∀ x : Spectrum A, ∀ a ∈ Aplus, x a ≤ 1) :
    Function.Injective fun x : Spectrum A ↦ x.toSpa (h x) :=
  fun x y hxy ↦ eq_of_toSpa_eq hu hc (huc x) (huc y) hxy

end TauCeti.Spectrum
