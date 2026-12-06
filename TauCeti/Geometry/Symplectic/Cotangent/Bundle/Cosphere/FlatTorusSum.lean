/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.FlatTorus.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sum
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Cosphere.AlmostExistence
import TauCeti.Topology.Covering.Clopen

/-!
# No contractible closed characteristics on a disjoint union of flat tori

Let `Q = Tⁿ ⊔ Tⁿ` be the disjoint union of two copies of the flat torus `Tⁿ = ℝⁿ / ℤⁿ`
(`TauCeti.FlatTorus`), a closed manifold with the flat metric on each copy
(`Bundle.instRiemannianBundleSum`). The projection `ℝⁿ → Tⁿ` followed by either inclusion
`Tⁿ → Q` is a covering map and a local Riemannian isometry, with empty fibres over the other copy,
and every point of `Q` lies in the image of one of the two
(`TauCeti.FlatTorus.exists_isCoveringMap_sum`). So every contractible closed geodesic of `Q` is
constant, and no level of the kinetic energy `K` of `T*Q`, the unit cosphere bundle
`S*Q = {K = 1/2}` among them, carries a closed characteristic contractible in `T*Q`
(`TauCeti.FlatTorus.not_hasContractibleClosedCharacteristic_kineticEnergy_sum`). Nor does any
level have the contractible almost existence property
(`TauCeti.FlatTorus.not_hasContractibleAlmostExistence_kineticEnergy_sum`).

This is the example showing that connectedness of `Q` cannot be dropped from Barraud, Damian,
Humilière and Oancea's Theorem A on closed characteristics near the zero section of the cotangent
bundle of a closed oriented manifold `Q`, in its first case: `Q` not aspherical and `π ∘ φ` of
degree `±1` for a map `φ : S → T*Q`. For `n = 2`, take `S = Q` and `φ` the zero section, so that
`π ∘ φ` is the identity, of degree `1`. Asphericity includes path connectedness, so `Q` is not
aspherical (`TauCeti.not_isAspherical_sum`), although each of its components is. The kinetic
energy is below `1/2` on the zero section, and `S*Q` bounds the relatively compact domain
`{K < 1/2}`, yet it carries no contractible closed characteristic.

## Main results

* `TauCeti.FlatTorus.exists_isCoveringMap_sum`: every point of `Tⁿ ⊔ Tⁿ` lies in the image of a
  covering map from `ℝⁿ` which is a local Riemannian isometry.
* `TauCeti.FlatTorus.not_hasContractibleClosedCharacteristic_kineticEnergy_sum`: no level of the
  kinetic energy of `Tⁿ ⊔ Tⁿ` carries a contractible closed characteristic.
* `TauCeti.FlatTorus.not_hasContractibleAlmostExistence_kineticEnergy_sum`: no level of it has the
  contractible almost existence property.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Theorems 5.10 and A.
-/

public section

open Set
open scoped Manifold

namespace TauCeti

local notation "ℝ^" n => EuclideanSpace ℝ (Fin n)

namespace FlatTorus

open CotangentBundle

variable {n : ℕ}

/-- **The disjoint union of two flat tori is covered by Euclidean spaces.** Every point of
`Tⁿ ⊔ Tⁿ` lies in the image of a covering map `ℝⁿ → Tⁿ ⊔ Tⁿ` which is a local Riemannian
isometry: the projection `ℝⁿ → Tⁿ` followed by the inclusion of the copy of `Tⁿ` containing the
point. -/
theorem exists_isCoveringMap_sum (p : FlatTorus n ⊕ FlatTorus n) :
    ∃ q : (ℝ^n) → FlatTorus n ⊕ FlatTorus n,
      IsLocalRiemannianIsometry 𝓘(ℝ, ℝ^n) 𝓘(ℝ, ℝ^n) q ∧ IsCoveringMap q ∧ p ∈ range q := by
  rcases p with x | x <;> obtain ⟨v, rfl⟩ := mk_surjective x
  · exact ⟨Sum.inl ∘ mk, isLocalRiemannianIsometry_sumInl.comp isLocalRiemannianIsometry_mk,
      isCoveringMap_mk.sumInl_comp, v, rfl⟩
  · exact ⟨Sum.inr ∘ mk, isLocalRiemannianIsometry_sumInr.comp isLocalRiemannianIsometry_mk,
      isCoveringMap_mk.sumInr_comp, v, rfl⟩

/-- **The cosphere bundles of a disjoint union of two flat tori carry no contractible closed
characteristics.** Write `Q = Tⁿ ⊔ Tⁿ` and `K` for the kinetic energy of its flat metric. No level
of `K`, the unit cosphere bundle `S*Q = {K = 1/2}` among them, carries a closed characteristic
contractible in a subset `W` of `T*Q`. -/
theorem not_hasContractibleClosedCharacteristic_kineticEnergy_sum
    (W : Set (CotangentBundle 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n))) (c : ℝ) :
    ¬(symplecticForm 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n)).HasContractibleClosedCharacteristic W
      (kineticEnergy 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n)) c :=
  not_hasContractibleClosedCharacteristic_kineticEnergy_of_isCoveringMap exists_isCoveringMap_sum
    W c

/-- **No contractible almost existence on a disjoint union of two flat tori.** Write
`Q = Tⁿ ⊔ Tⁿ` and `K` for the kinetic energy of its flat metric. No level of `K`, the unit cosphere
bundle `S*Q = {K = 1/2}` among them, has the contractible almost existence property in a subset
`W` of `T*Q`. -/
theorem not_hasContractibleAlmostExistence_kineticEnergy_sum
    (W : Set (CotangentBundle 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n))) (c : ℝ) :
    ¬(symplecticForm 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n)).HasContractibleAlmostExistence W
      (kineticEnergy 𝓘(ℝ, ℝ^n) (FlatTorus n ⊕ FlatTorus n)) c :=
  not_hasContractibleAlmostExistence_kineticEnergy_of_isCoveringMap exists_isCoveringMap_sum W c

end FlatTorus

end TauCeti
