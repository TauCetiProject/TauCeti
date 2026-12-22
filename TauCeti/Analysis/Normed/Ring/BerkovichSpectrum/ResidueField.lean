/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.BerkovichSpectrum
public import TauCeti.Analysis.Normed.Unbundled.MulRingSeminorm.ResidueField

/-!
# Completed residue fields of points of the Berkovich spectrum

For a point `x` of the Berkovich spectrum `M(A)` of a seminormed commutative ring `A`, the
completed residue field `ℋ(x)` is the completed residue field
`x.toMulRingSeminorm.ResidueField` of the underlying multiplicative seminorm, and
`x.toMulRingSeminorm.residueMap : A →+* ℋ(x)` is the evaluation at `x`. Because `x` is dominated
by the norm, evaluation is a bounded, indeed contractive, ring homomorphism
(`TauCeti.Spectrum.isBounded_residueMap`, `TauCeti.Spectrum.norm_residueMap_le`), and pulling
back the norm of `ℋ(x)` along it recovers `x`
(`TauCeti.Spectrum.comap_residueMap_normPoint`). So every point of `M(A)` comes from a bounded
map to a complete valued field, and by the universal property `MulRingSeminorm.residueFieldLift`
every such map realizing `x` factors isometrically through `ℋ(x)`. A bounded ring homomorphism
`f : A →+* B` with `y ∈ M(B)` induces the isometric embedding
`MulRingSeminorm.residueFieldMap f _ : ℋ(f* y) →+* ℋ(y)`.

## References

* V. G. Berkovich, *Spectral theory and analytic geometry over non-Archimedean fields*,
  Mathematical Surveys and Monographs 33, AMS, 1990, §1.2.
* M. Temkin, *Introduction to Berkovich analytic spaces*, §2.2.2.
-/

public section

namespace TauCeti.Spectrum

variable {A : Type*} [SeminormedCommRing A]

/-- Evaluation at a point of the Berkovich spectrum, the map to its completed residue field, does
not increase norms. -/
theorem norm_residueMap_le (x : Spectrum A) (a : A) : ‖x.toMulRingSeminorm.residueMap a‖ ≤ ‖a‖ := by
  simpa using x.apply_le_norm a

/-- Evaluation at a point of the Berkovich spectrum, the map to its completed residue field, is
bounded: it does not increase norms (`TauCeti.Spectrum.norm_residueMap_le`). -/
theorem isBounded_residueMap (x : Spectrum A) : x.toMulRingSeminorm.residueMap.IsBounded :=
  ⟨1, one_pos, fun a ↦ by simpa using x.norm_residueMap_le a⟩

/-- Pulling back the norm of the completed residue field `ℋ(x)` along evaluation at `x` gives
back the point `x`. -/
@[simp]
theorem comap_residueMap_normPoint (x : Spectrum A) :
    comap x.toMulRingSeminorm.residueMap x.isBounded_residueMap normPoint = x :=
  ext fun a ↦ by simp

end TauCeti.Spectrum
