/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Basic
public import TauCeti.Topology.Algebra.Group.DoubleCoset

/-!
# Functoriality of class sets

Let `R` be a Dedekind domain with fraction field `K`, and let `G' → G` be a homomorphism of affine
groups over `K`, with coordinate map `φ : O(G) → O(G')`. If it carries a subgroup `U'` of
`G'(𝔸_{K,f})` into a subgroup `U` of `G(𝔸_{K,f})`, then it induces a map of class sets

`G'(K)\G'(𝔸_{K,f})/U' → G(K)\G(𝔸_{K,f})/U`.

This file defines that map, `TauCeti.AdelicPoints.ClassSet.map`, and proves that it is functorial
and continuous. It is surjective when `G'(𝔸_{K,f}) → G(𝔸_{K,f})` is, and injective when `G' → G` has
a retraction `G → G'` that carries `U` into `U'`.

The class sets also do not change when `R` is replaced by an integral extension with the same
fraction field, for example `ℤ` by `𝓞 ℚ` (`TauCeti.AdelicPoints.ClassSet.extensionEquiv`).

## Main declarations

* `TauCeti.AdelicPoints.ClassSet.map`: the map of class sets induced by a homomorphism.
* `TauCeti.AdelicPoints.ClassSet.map_id`, `TauCeti.AdelicPoints.ClassSet.map_map`: functoriality.
* `TauCeti.AdelicPoints.ClassSet.map_surjective`,
  `TauCeti.AdelicPoints.ClassSet.map_injective_of_leftInverse`: criteria for surjectivity and
  injectivity.
* `TauCeti.AdelicPoints.ClassSet.extensionEquiv`: change of the ring of integers.
-/

public section

open IsDedekindDomain WithConv

namespace TauCeti.AdelicPoints

variable {R K : Type*} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {H H' H'' : Type*} [Semiring H] [HopfAlgebra K H] [Semiring H']
  [HopfAlgebra K H'] [Semiring H''] [HopfAlgebra K H'']

namespace ClassSet

variable {U : Subgroup (FiniteAdelicPoints R K H)} {U' : Subgroup (FiniteAdelicPoints R K H')}
  {U'' : Subgroup (FiniteAdelicPoints R K H'')}

/-- **The map of class sets** `G'(K)\G'(𝔸_{K,f})/U' → G(K)\G(𝔸_{K,f})/U` induced by a homomorphism
`G' → G` of affine groups, with coordinate map `φ`, that carries `U'` into `U`. -/
noncomputable def map (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) :
    ClassSet U' → ClassSet U :=
  DoubleCoset.quotientMap (BialgHom.mapDomain φ) (range_finiteDiagonal_le_comap_mapDomain R φ) hU

/-- The map of class sets is the map of double coset spaces induced by the homomorphism on finite
adelic points. -/
theorem map_def (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) :
    map φ hU = DoubleCoset.quotientMap (BialgHom.mapDomain φ)
      (range_finiteDiagonal_le_comap_mapDomain R φ) hU :=
  (rfl)

/-- The map induced by `G' → G` sends the class of a point to the class of its image. -/
@[simp]
theorem map_mk (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (x : FiniteAdelicPoints R K H') :
    map φ hU (DoubleCoset.mk _ _ x) = DoubleCoset.mk _ _ (BialgHom.mapDomain φ x) := by
  rw [map_def, DoubleCoset.quotientMap_apply_mk]

/-- The identity homomorphism induces the identity on class sets. -/
@[simp]
theorem map_id (hU : U ≤ U.comap (BialgHom.mapDomain (.id K H))) (q : ClassSet U) :
    map (.id K H) hU q = q := by
  simp only [map_def, BialgHom.mapDomain_id, DoubleCoset.quotientMap_id, id_eq]

/-- The map of class sets induced by a composite homomorphism `G'' → G' → G` is the composite of the
maps induced by the two factors. -/
@[simp]
theorem map_map (φ : H →ₐc[K] H') (ψ : H' →ₐc[K] H'')
    (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) (hU' : U'' ≤ U'.comap (BialgHom.mapDomain ψ))
    (q : ClassSet U'') :
    map φ hU (map ψ hU' q) = map (ψ.comp φ) (hU'.trans ((Subgroup.comap_mono hU).trans_eq
      (by rw [Subgroup.comap_comap, BialgHom.mapDomain_comp]))) q := by
  simp only [map_def, BialgHom.mapDomain_comp, DoubleCoset.quotientMap_comp
    (range_finiteDiagonal_le_comap_mapDomain R ψ) hU' (range_finiteDiagonal_le_comap_mapDomain R φ)
    hU, Function.comp_apply]

/-- The map of class sets is continuous. -/
@[fun_prop]
theorem continuous_map (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) :
    Continuous (map φ hU) := by
  rw [map_def]
  exact DoubleCoset.continuous_quotientMap (BialgHom.continuous_mapDomain φ) _ hU

/-- The map of class sets induced by `G' → G` is surjective when every finite adelic point of `G`
lifts to `G'`. -/
theorem map_surjective (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (hφ : Function.Surjective
      (BialgHom.mapDomain φ : FiniteAdelicPoints R K H' →* FiniteAdelicPoints R K H)) :
    Function.Surjective (map φ hU) := by
  rw [map_def, DoubleCoset.quotientMap_surjective_iff, MonoidHom.range_eq_top.2 hφ,
    Subgroup.coe_top, Set.mul_univ_of_one_mem (one_mem _), Set.univ_mul_of_one_mem (one_mem _)]

/-- Let `G' → G` have a retraction `G → G'`: on coordinates, `φ : O(G) → O(G')` and
`ρ : O(G') → O(G)` with `φ ∘ ρ = id`. If the retraction carries `U` into `U'`, then the map of class
sets induced by `G' → G` is injective. -/
theorem map_injective_of_leftInverse {φ : H →ₐc[K] H'} {ρ : H' →ₐc[K] H}
    (hφρ : Function.LeftInverse φ ρ) (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (hU' : U ≤ U'.comap (BialgHom.mapDomain ρ)) : Function.Injective (map φ hU) := by
  have hid : φ.comp ρ = .id K H' := BialgHom.ext hφρ
  rw [map_def]
  refine DoubleCoset.quotientMap_injective_of_leftInverse (ψ := BialgHom.mapDomain ρ) (fun x ↦ ?_)
    _ hU (range_finiteDiagonal_le_comap_mapDomain R ρ) hU'
  rw [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hid, BialgHom.mapDomain_id,
    MonoidHom.id_apply]

end ClassSet

/-! ### Change of the ring of integers -/

section ChangeOfIntegers

variable (B : Type*) [CommRing B] [IsDedekindDomain B] [Algebra R B] [Algebra.IsIntegral R B]
  [Algebra B K] [IsFractionRing B K] [IsScalarTower R B K]

variable (R K H) in
/-- The change of the ring of integers carries the rational points onto the rational points. -/
theorem map_range_finiteDiagonal_finiteAdelicPointsExtensionContinuousMulEquiv :
    (finiteDiagonal R K H).range.map
        (finiteAdelicPointsExtensionContinuousMulEquiv R K H B :
          FiniteAdelicPoints R K H →* FiniteAdelicPoints B K H) =
      (finiteDiagonal B K H).range := by
  rw [MonoidHom.map_range]
  exact congrArg MonoidHom.range
    (MonoidHom.ext finiteAdelicPointsExtensionContinuousMulEquiv_finiteDiagonal)

namespace ClassSet

variable (R) {B} (U : Subgroup (FiniteAdelicPoints B K H))

/-- **Class sets do not depend on the ring of integers.** Let `B / R` be an integral extension of
Dedekind domains with the same fraction field `K`, for example `𝓞 ℚ / ℤ`. For a subgroup `U` of the
finite adelic points formed with `B`, the class set at the preimage of `U` in those formed with `R`
is the class set at `U`. -/
noncomputable def extensionEquiv :
    ClassSet (U.comap (finiteAdelicPointsExtensionContinuousMulEquiv R K H B :
      FiniteAdelicPoints R K H →* FiniteAdelicPoints B K H)) ≃ ClassSet U :=
  DoubleCoset.quotientCongr _ _ (finiteAdelicPointsExtensionContinuousMulEquiv R K H B).toMulEquiv
    (map_range_finiteDiagonal_finiteAdelicPointsExtensionContinuousMulEquiv R K H B)
    (Subgroup.map_comap_eq_self_of_surjective
      (finiteAdelicPointsExtensionContinuousMulEquiv R K H B).surjective U)

/-- The change of the ring of integers on class sets is the one on finite adelic points. -/
@[simp]
theorem extensionEquiv_mk (x : FiniteAdelicPoints R K H) :
    extensionEquiv R U (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ (finiteAdelicPointsExtensionContinuousMulEquiv R K H B x) :=
  DoubleCoset.quotientCongr_apply_mk ..

/-- The inverse of the change of the ring of integers on class sets is the one on finite adelic
points. -/
@[simp]
theorem extensionEquiv_symm_mk (x : FiniteAdelicPoints B K H) :
    (extensionEquiv R U).symm (DoubleCoset.mk _ _ x) =
      DoubleCoset.mk _ _ ((finiteAdelicPointsExtensionContinuousMulEquiv R K H B).symm x) :=
  DoubleCoset.quotientCongr_symm_apply_mk ..

end ClassSet

end ChangeOfIntegers

end TauCeti.AdelicPoints
