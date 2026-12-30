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

## Main declarations

* `TauCeti.AdelicPoints.ClassSet.map`: the map of class sets induced by a homomorphism.
* `TauCeti.AdelicPoints.ClassSet.map_id`, `TauCeti.AdelicPoints.ClassSet.map_map`: functoriality.
* `TauCeti.AdelicPoints.ClassSet.map_surjective`,
  `TauCeti.AdelicPoints.ClassSet.map_injective_of_leftInverse`: criteria for surjectivity and
  injectivity.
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
    map (.id K H) hU q = q :=
  q.inductionOn fun x ↦ by
    rw [map_mk, BialgHom.mapDomain_id, MonoidHom.id_apply]

/-- The map of class sets induced by a composite homomorphism `G'' → G' → G` is the composite of the
maps induced by the two factors. -/
theorem map_map (φ : H →ₐc[K] H') (ψ : H' →ₐc[K] H'')
    (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) (hU' : U'' ≤ U'.comap (BialgHom.mapDomain ψ))
    (hU'' : U'' ≤ U.comap (BialgHom.mapDomain (ψ.comp φ))) (q : ClassSet U'') :
    map φ hU (map ψ hU' q) = map (ψ.comp φ) hU'' q :=
  q.inductionOn fun x ↦ by
    rw [map_mk, map_mk, map_mk, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The map of class sets is continuous. -/
@[fun_prop]
theorem continuous_map (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ)) :
    Continuous (map φ hU) :=
  (DoubleCoset.isOpenQuotientMap_mk _ _).isQuotientMap.continuous_iff.2 <|
    ((DoubleCoset.isOpenQuotientMap_mk _ _).continuous.comp
      (BialgHom.continuous_mapDomain φ)).congr fun x ↦ (map_mk φ hU x).symm

/-- The map of class sets induced by `G' → G` is surjective when every finite adelic point of `G`
lifts to `G'`. -/
theorem map_surjective (φ : H →ₐc[K] H') (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (hφ : Function.Surjective
      (BialgHom.mapDomain φ : FiniteAdelicPoints R K H' →* FiniteAdelicPoints R K H)) :
    Function.Surjective (map φ hU) := fun q ↦ q.inductionOn fun x ↦ by
  obtain ⟨y, rfl⟩ := hφ x
  exact ⟨DoubleCoset.mk _ _ y, map_mk φ hU y⟩

/-- Let `G' → G` have a retraction `G → G'`: on coordinates, `φ : O(G) → O(G')` and
`ρ : O(G') → O(G)` with `φ ∘ ρ = id`. If the retraction carries `U` into `U'`, then the map of class
sets induced by `G' → G` is injective. -/
theorem map_injective_of_leftInverse {φ : H →ₐc[K] H'} {ρ : H' →ₐc[K] H}
    (hφρ : Function.LeftInverse φ ρ) (hU : U' ≤ U.comap (BialgHom.mapDomain φ))
    (hU' : U ≤ U'.comap (BialgHom.mapDomain ρ)) : Function.Injective (map φ hU) := by
  have hid : φ.comp ρ = .id K H' := BialgHom.ext hφρ
  refine Function.LeftInverse.injective (g := map ρ hU') fun q ↦ ?_
  have h := hU.trans ((Subgroup.comap_mono hU').trans_eq (Subgroup.comap_comap _ _ _))
  rw [← BialgHom.mapDomain_comp] at h
  rw [map_map ρ φ hU' hU h]
  simp only [hid, map_id]

end ClassSet

end TauCeti.AdelicPoints
