/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LowDimTopology.DehnSurgery.LensSpace
public import TauCeti.AlgebraicTopology.UniversalCover.LensSpace.Homeomorph

/-!
# The unoriented lens-space description of unknot surgery

The landed surgery theorem gives weights ℓ₁ = -qℓ₀. Normalizing the first weight and
conjugating the second coordinate gives the orientation-free description L(p, q).
The residue q is a unit because both original weights are units. No additional
hypothesis on the filling or its gluing is needed.

## References

Hatcher, *Notes on Basic 3-Manifold Topology*, Section 2.1, printed pages 31–32.
-/

public section

namespace TauCeti.DehnFilling

variable {p : ℕ} [NeZero p] {ℓ : Fin 2 → (ZMod p)ˣ} {q : ℤ}
variable {Y : Type*} [TopologicalSpace Y]

omit [NeZero p] in
/-- The canonical unit encoding the surgery denominator has residue q. -/
theorem unknot_slopeValue_unit_eq (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0) :
    ((-(ℓ 1 * (ℓ 0)⁻¹) : (ZMod p)ˣ) : ZMod p) = q := by
  change ↑(-(ℓ 1 * (ℓ 0)⁻¹)) = (q : ZMod p)
  rw [Units.val_neg, Units.val_mul, hℓ, mul_assoc, Units.mul_inv, mul_one, neg_neg]

/-- Every matrix-isotopic p/q filling of the unknot exterior is homeomorphic to
L(p,q), with q represented by the canonical unit determined by the original weights.
The hypotheses are exactly those of the landed surgery theorem. -/
theorem nonempty_homeomorph_lensSpace_one_q_of_unknot_slopeValue
    (hℓ : (ℓ 1 : ZMod p) = -q * ℓ 0)
    (F : DehnFilling isSolidTorusNeighborhood_unknotSolidTorus
      (isSolidTorusNeighborhood_unknotSolidTorus.framedBoundaryTorus.slopeEquiv.symm
        (slopeValue (p, q))) Y)
    {A : GL (Fin 2) ℤ}
    (hA : Isotopic F.gluing.toContinuousMap A.torusHomeomorph.toContinuousMap) :
    Nonempty (Y ≃ₜ LensSpace p ![1, -(ℓ 1 * (ℓ 0)⁻¹)]) := by
  obtain ⟨e⟩ := nonempty_homeomorph_lensSpace_of_unknot_slopeValue hℓ F hA
  exact ⟨e.trans ((LensSpace.homeomorphNormalize p ℓ).trans
    (LensSpace.homeomorphNeg p (ℓ 1 * (ℓ 0)⁻¹)))⟩

end TauCeti.DehnFilling
