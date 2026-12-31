/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.SArithmetic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.PointTopology.Group

/-!
# `S`-arithmetic subgroups and homomorphisms of algebraic groups

Let `R` be a Dedekind domain with fraction field `K` and compact local integers, let `S` be a set of
height one primes of `R`, and let `G → G'` be a homomorphism of affine groups over `K`, given by a
homomorphism `φ` of coordinate Hopf algebras. If `Γ ≤ G(K)` and `Γ' ≤ G'(K)` are `S`-arithmetic,
then the elements of `Γ` with image in `Γ'` form a subgroup of finite index in `Γ`. If `G → G'` is a
closed immersion, then the preimage of `Γ'` in `G(K)` is itself `S`-arithmetic: this is the
statement that `G(K) ∩ Γ'` is `S`-arithmetic for a closed subgroup `G` of `G'`.

Both follow from the description of `S`-arithmetic subgroups by compact open subgroups of the points
over the finite adeles away from `S`: the preimage of an open subgroup is open, and the preimage of
a compact set under a closed embedding is compact.

## Main results

* `TauCeti.AdelicPoints.IsSArithmetic.isFiniteRelIndex_comap_mapDomain`: the preimage of `Γ'` has
  finite index in `Γ`.
* `TauCeti.AdelicPoints.IsSArithmetic.isFiniteRelIndex_map_mapDomain`: `Γ'` contains a subgroup of
  finite index of the image of `Γ`.
* `TauCeti.AdelicPoints.IsSArithmetic.comap_mapDomain`: the preimage of an `S`-arithmetic subgroup
  under a closed immersion is `S`-arithmetic.

## References

* D. Witte Morris, *Introduction to Arithmetic Groups*, Deductive Press, 2015, Proposition 9.4.5,
  for the images of arithmetic subgroups under surjective homomorphisms.
-/

public section

open IsDedekindDomain

namespace TauCeti.AdelicPoints

universe u

variable {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type u} [Field K] [Algebra R K]
  [IsFractionRing R K] {S : Set (HeightOneSpectrum R)}

/-- The rational diagonal away from `S` is natural in the group. -/
theorem finiteAwayDiagonal_mapDomain {H H' : Type*} [Semiring H] [Bialgebra K H] [Semiring H']
    [Bialgebra K H'] (φ : H' →ₐc[K] H) (g : WithConv (H →ₐ[K] K)) :
    finiteAwayDiagonal R K H' S (BialgHom.mapDomain φ g) =
      BialgHom.mapDomain φ (finiteAwayDiagonal R K H S g) := by
  ext h
  simp

/-- The preimage in `G(K)` of the rational points of `G'` in a subgroup `W` of the points over the
finite adeles away from `S`, under a homomorphism `G → G'`, consists of the rational points of `G`
in the preimage of `W`. -/
theorem comap_mapDomain_comap_finiteAwayDiagonal {H H' : Type*} [CommRing H] [HopfAlgebra K H]
    [CommRing H'] [HopfAlgebra K H'] (φ : H' →ₐc[K] H) (W : Subgroup (FiniteAwayPoints R K H' S)) :
    (W.comap (finiteAwayDiagonal R K H' S)).comap (BialgHom.mapDomain (A := K) φ) =
      (W.comap (BialgHom.mapDomain φ)).comap (finiteAwayDiagonal R K H S) := by
  ext g
  simp only [Subgroup.mem_comap, finiteAwayDiagonal_mapDomain]

variable {H H' : Type u} [CommRing H] [HopfAlgebra K H] [CommRing H'] [HopfAlgebra K H']
  [∀ v : HeightOneSpectrum R, CompactSpace (v.adicCompletionIntegers K)]
  {Γ : Subgroup (WithConv (H →ₐ[K] K))} {Γ' : Subgroup (WithConv (H' →ₐ[K] K))}

/-- **Homomorphisms and `S`-arithmetic subgroups.** For a homomorphism `G → G'` of affine groups
over `K` and `S`-arithmetic subgroups `Γ` of `G(K)` and `Γ'` of `G'(K)`, the preimage of `Γ'` in
`G(K)` meets `Γ` in a subgroup of finite index. -/
theorem IsSArithmetic.isFiniteRelIndex_comap_mapDomain (hΓ : IsSArithmetic S Γ)
    (hΓ' : IsSArithmetic S Γ') (φ : H' →ₐc[K] H) :
    (Γ'.comap (BialgHom.mapDomain φ)).IsFiniteRelIndex Γ := by
  obtain ⟨W, hWc, -, hW⟩ := hΓ.exists_commensurable_comap_finiteAwayDiagonal
  obtain ⟨W', -, hWo', hW'⟩ := hΓ'.exists_commensurable_comap_finiteAwayDiagonal
  have h : (W'.comap (BialgHom.mapDomain φ)).IsFiniteRelIndex W :=
    Subgroup.isFiniteRelIndex_of_isOpen_of_isCompact
      (hWo'.preimage (BialgHom.continuous_mapDomain φ)) hWc
  have h' := h.comap (finiteAwayDiagonal R K H S)
  rw [← comap_mapDomain_comap_finiteAwayDiagonal] at h'
  exact ((hW'.1.comap _).trans h').trans hW.2

/-- **Images of `S`-arithmetic subgroups.** For a homomorphism `G → G'` of affine groups over `K`
and `S`-arithmetic subgroups `Γ` of `G(K)` and `Γ'` of `G'(K)`, the group `Γ'` meets the image of
`Γ` in a subgroup of finite index of that image. -/
theorem IsSArithmetic.isFiniteRelIndex_map_mapDomain (hΓ : IsSArithmetic S Γ)
    (hΓ' : IsSArithmetic S Γ') (φ : H' →ₐc[K] H) :
    Γ'.IsFiniteRelIndex
      (Γ.map (BialgHom.mapDomain φ : WithConv (H →ₐ[K] K) →* WithConv (H' →ₐ[K] K))) :=
  Subgroup.isFiniteRelIndex_comap_iff.1 (hΓ.isFiniteRelIndex_comap_mapDomain hΓ' φ)

/-- **Closed subgroups.** For a closed immersion `G → G'` of affine groups over `K`, given by a
surjection of coordinate Hopf algebras, the preimage in `G(K)` of an `S`-arithmetic subgroup of
`G'(K)` is `S`-arithmetic. -/
theorem IsSArithmetic.comap_mapDomain (hΓ' : IsSArithmetic S Γ') {φ : H' →ₐc[K] H}
    (hφ : Function.Surjective φ) : IsSArithmetic S (Γ'.comap (BialgHom.mapDomain φ)) := by
  have := hΓ'.finiteType
  have : Algebra.FiniteType K H := .of_surjective (φ : H' →ₐ[K] H) hφ
  obtain ⟨W', hWc', hWo', hW'⟩ := hΓ'.exists_commensurable_comap_finiteAwayDiagonal
  have h := isSArithmetic_comap_finiteAwayDiagonal (W := W'.comap (BialgHom.mapDomain φ))
    ((BialgHom.isClosedEmbedding_mapDomain_of_surjective hφ).isCompact_preimage hWc')
    (hWo'.preimage (BialgHom.continuous_mapDomain φ))
  refine h.of_commensurable ?_
  rw [← comap_mapDomain_comap_finiteAwayDiagonal]
  exact hW'.comap _

end TauCeti.AdelicPoints
