/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.K3Lattice.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Divisibility
import TauCeti.LinearAlgebra.IntegralLattice.Even

/-!
# Disjoint roots and the Enriques anti-invariant lattice

Let `ι` be the Enriques involution of the K3 lattice `Λ`. If a root `c` is orthogonal
to `ι c`, their difference belongs to the anti-invariant lattice
`T = U ⊕ U(2) ⊕ E₈(-2)`. It is primitive, has square `-4`, and has divisibility exactly
two in `T`. These are the numerical properties of the difference of the two disjoint
rational curves above a nodal curve on an Enriques surface.
`exists_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution` provides the vector of `T`, and
the three theorems below give its properties.

The divisibility is computed in `T`, rather than in the unimodular lattice `Λ`.
The difference pairs evenly with every vector of `T`, since its pairing with an
anti-invariant vector is twice the pairing with `c`. Unimodularity of `Λ` supplies a vector
pairing to one with the primitive difference; its anti-invariant difference then pairs to two.

## References

* V. Gritsenko and K. Hulek, *Moduli of polarized Enriques surfaces*, §3, equation (8).
-/

public section

namespace TauCeti.IntegralLattice

private theorem norm_sub_k3EnriquesInvolution (c : k3Lattice)
    (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0) :
    k3Lattice.norm ((c : _) - k3EnriquesInvolution c) = -4 := by
  rw [norm_sub, Isometry.norm_apply, hc, horth]
  norm_num

private theorem integralNorm_sub_carrierEquiv {c : k3Lattice}
    (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0) :
    k3Lattice.integralNorm (c - k3EnriquesInvolution.carrierEquiv c) = -4 := by
  apply Int.cast_injective (α := ℚ)
  simpa using norm_sub_k3EnriquesInvolution c hc horth

private theorem isPrimitive_sub_carrierEquiv {c : k3Lattice}
    (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0) :
    IsPrimitive (c - k3EnriquesInvolution.carrierEquiv c) :=
  isEven_k3Lattice.isPrimitive_of_squarefree_of_integralNorm_eq_two_mul
    (m := -2) ((Int.squarefree_natAbs (n := (-2 : ℤ))).mp (by
      simpa using Nat.prime_two.squarefree))
    (by simpa using integralNorm_sub_carrierEquiv hc horth)

private theorem carrierMap_eq_sub_carrierEquiv {c : k3Lattice}
    {t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)}
    (ht : k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c) :
    isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.carrierMap t =
      c - k3EnriquesInvolution.carrierEquiv c := by
  apply Subtype.ext
  simpa using ht

/-- The pairing of a difference `c - ι c` with an anti-invariant vector is twice
its pairing with `c`. -/
private theorem k3Lattice_form_sub_involution_antiInvariantMap (c : k3Lattice)
    (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ))) :
    k3Lattice.form ((c : _) - k3EnriquesInvolution c) (k3EnriquesAntiInvariantMap t) =
      2 * k3Lattice.form c (k3EnriquesAntiInvariantMap t) := by
  have h := k3EnriquesInvolution.map_app (c : _) (k3EnriquesAntiInvariantMap t)
  rw [k3EnriquesInvolution_k3EnriquesAntiInvariantMap, map_neg] at h
  rw [map_sub, LinearMap.sub_apply]
  linarith

private theorem divisibility_antiInvariant_sub (c : k3Lattice)
    (t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice))
    (ht : k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c)
    (hp : IsPrimitive (c - k3EnriquesInvolution.carrierEquiv c)) :
    (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)).divisibility t = 2 := by
  let T := hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)
  have htwo : (2 : ℤ) ∣ (T.divisibility t : ℤ) := by
    apply (T.dvd_divisibility_iff t 2).mpr
    intro w
    refine ⟨k3Lattice.integralForm c
      (isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.carrierMap w), ?_⟩
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.integralForm_cast_eq_form_apply,
      k3Lattice.integralForm_cast, IsPrimitiveEmbedding.coe_carrierMap_apply, ht,
      k3Lattice_form_sub_involution_antiInvariantMap]
  obtain ⟨w, hw⟩ := isUnimodular_k3Lattice.exists_integralForm_eq_one hp
  obtain ⟨s, hs⟩ := exists_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution w
  have hw' : k3Lattice.form ((c : _) - k3EnriquesInvolution c) w = 1 := by
    simpa using congrArg (Int.cast : ℤ → ℚ) hw
  have hts : T.integralForm t s = 2 := by
    apply Int.cast_injective (α := ℚ)
    rw [isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.integralForm_cast_eq_form_apply,
      ht, hs, k3Lattice.isSymm.eq]
    have he := k3Lattice_form_sub_involution_antiInvariantMap w
      (t : (Fin 2 → ℚ) × ((Fin 2 → ℚ) × (Fin 8 → ℚ)))
    rw [ht, k3Lattice.isSymm.eq (w : _), hw'] at he
    simpa using he
  have hdvd := T.divisibility_dvd t s
  rw [hts] at hdvd
  exact_mod_cast Int.dvd_antisymm (Int.natCast_nonneg _) (by norm_num) hdvd htwo

/-- If a root `c` of the K3 lattice is orthogonal to `ι c`, a vector of the anti-invariant
lattice with image `c - ι c` is primitive. -/
theorem isPrimitive_of_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution
    {c : k3Lattice} (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0)
    {t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)}
    (ht : k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c) : IsPrimitive t :=
  IsPrimitive.of_map (g := isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.carrierMap)
    (carrierMap_eq_sub_carrierEquiv ht ▸ isPrimitive_sub_carrierEquiv hc horth)

/-- If a root `c` of the K3 lattice is orthogonal to `ι c`, a vector of the anti-invariant
lattice with image `c - ι c` has square `-4`. -/
theorem norm_eq_neg_four_of_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution
    {c : k3Lattice} (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0)
    {t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)}
    (ht : k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c) :
    (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)).norm t = -4 := by
  rw [← integralNorm_cast,
    ← isPrimitiveEmbedding_k3EnriquesAntiInvariantMap.integralNorm_carrierMap,
    carrierMap_eq_sub_carrierEquiv ht, integralNorm_sub_carrierEquiv hc horth]
  norm_num

/-- If a root `c` of the K3 lattice is orthogonal to `ι c`, a vector of the anti-invariant
lattice with image `c - ι c` has divisibility `2` in that lattice. -/
theorem divisibility_eq_two_of_k3EnriquesAntiInvariantMap_eq_sub_k3EnriquesInvolution
    {c : k3Lattice} (hc : k3Lattice.norm c = -2)
    (horth : k3Lattice.form c (k3EnriquesInvolution c) = 0)
    {t : hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)}
    (ht : k3EnriquesAntiInvariantMap t = (c : _) - k3EnriquesInvolution c) :
    (hyperbolicPlane.orthogonalSum ((2 : ℤ) • enriquesNumericalLattice)).divisibility t = 2 :=
  divisibility_antiInvariant_sub c t ht (isPrimitive_sub_carrierEquiv hc horth)

end TauCeti.IntegralLattice
