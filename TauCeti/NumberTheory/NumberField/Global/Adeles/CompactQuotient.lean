/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.FundamentalDomain
public import TauCeti.Topology.Instances.Matrix.Prod

/-!
# Compactness of the additive adele quotient

For a number field `K`, the diagonal copy of `K` is cocompact in its adele ring.  Equivalently,
the additive quotient `𝔸[K] / K` is compact.

The proof uses a compact set of representatives: the closure of the fundamental domain `F × Ô`
of `TauCeti.GlobalNumberFields.adeleFundamentalDomain`, the product of the half-open fundamental
parallelotope of the Minkowski lattice with the integral finite adeles.  It is compact
(`TauCeti.GlobalNumberFields.isCompact_closure_adeleFundamentalDomain`) and contains a translate
by `K` of every adele, so it maps onto the quotient.

Together with the discreteness of the principal subgroup, this identifies the diagonal number
field as a lattice in the additive adele ring.  The compact quotient is also the additive global
finiteness input used in the compactness theorem for the norm-one idele class group.

## Main results

* `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_sub_algebraMap_mem`: there is a
  compact set of representatives for the additive adele quotient.
* `TauCeti.GlobalNumberFields.compactSpace_quotient_principalSubgroup`: the quotient of the adele
  ring by the diagonal copy of the number field is compact.
* `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`: entrywise, there is a
  compact set of adelic matrices containing a translate of every adelic matrix by a matrix over
  the number field.
* `TauCeti.GlobalNumberFields.compactSpace_quotient_principalMatrixProdSubgroup`: so the quotient
  of the adelic matrices, given by their archimedean and finite components, by the matrices over
  the number field (`TauCeti.GlobalNumberFields.principalMatrixProdSubgroup`) is compact.

## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §14.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section

open IsDedekindDomain HeightOneSpectrum NumberField
open scoped NumberField.AdeleRing

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- There is a compact set of representatives for the additive adele quotient: every adele can be
translated by a diagonal element of `K` into this set. -/
theorem exists_isCompact_forall_exists_sub_algebraMap_mem :
    ∃ D : Set 𝔸[K], IsCompact D ∧
      ∀ a : 𝔸[K], ∃ x : K, a - algebraMap K 𝔸[K] x ∈ D :=
  ⟨closure (adeleFundamentalDomain K), isCompact_closure_adeleFundamentalDomain K, fun a ↦
    (existsUnique_sub_algebraMap_mem_adeleFundamentalDomain K a).exists.imp
      fun _ h ↦ subset_closure h⟩

/-- **The additive adele class group is compact.** The quotient of the adele ring by the diagonal
copy of the number field is compact. -/
noncomputable instance compactSpace_quotient_principalSubgroup :
    CompactSpace (𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  classical
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  let q : 𝔸[K] → 𝔸[K] ⧸ AdeleRing.principalSubgroup (𝓞 K) K :=
    QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K)
  have hq : Continuous q := continuous_quot_mk
  have hsurj : Set.SurjOn q D Set.univ := by
    intro c _
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective
      (AdeleRing.principalSubgroup (𝓞 K) K) c
    obtain ⟨x, hx⟩ := hcover a
    refine ⟨a - algebraMap K 𝔸[K] x, hx, ?_⟩
    dsimp only [q]
    rw [map_sub]
    have hprincipal : algebraMap K 𝔸[K] x ∈
        AdeleRing.principalSubgroup (𝓞 K) K := ⟨x, rfl⟩
    have hqprincipal : QuotientAddGroup.mk' (AdeleRing.principalSubgroup (𝓞 K) K)
        (algebraMap K 𝔸[K] x) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr hprincipal
    rw [hqprincipal, sub_zero]
  refine ⟨?_⟩
  have himage : q '' D = Set.univ :=
    hsurj.image_eq_of_mapsTo fun _ _ ↦ Set.mem_univ _
  rw [← himage]
  exact hD.image hq

/-- There is a compact set `C` of adelic matrices, given by their archimedean and finite
components, such that every adelic matrix `M` has a translate `M + q` by a matrix `q` over `K`
in `C`. -/
theorem exists_isCompact_forall_exists_add_map_mem (ι κ : Type*) :
    ∃ C : Set (Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]), IsCompact C ∧
      ∀ M : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K], ∃ q : Matrix ι κ K,
        (M.1 + q.map (algebraMap K _), M.2 + q.map (algebraMap K _)) ∈ C := by
  -- Entrywise, `C` is a compact set of representatives of `𝔸[K] / K`.
  obtain ⟨D, hD, hcover⟩ := exists_isCompact_forall_exists_sub_algebraMap_mem K
  refine ⟨Matrix.prodHomeomorph ι κ (InfiniteAdeleRing K) 𝔸ᶠ[K] ''
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ D,
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ hD).image
      (Matrix.prodHomeomorph _ _ _ _).continuous, fun M ↦ ?_⟩
  choose q hq using fun i j ↦ hcover ((Matrix.prodHomeomorph _ _ _ _).symm M i j)
  refine ⟨-Matrix.of q, (Matrix.prodHomeomorph _ _ _ _).symm M - (Matrix.of q).map (algebraMap K _),
    fun i _ j _ ↦ hq i j, ?_⟩
  ext i j <;> simp [sub_eq_add_neg]

/-- The matrices `(q, q)` with `q ∈ M_{ι × κ}(K)`, embedded in the adelic matrices given by their
archimedean and finite components. -/
noncomputable def principalMatrixProdSubgroup (ι κ : Type*) :
    AddSubgroup (Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) :=
  ((algebraMap K (InfiniteAdeleRing K)).toAddMonoidHom.mapMatrix.prod
    (algebraMap K 𝔸ᶠ[K]).toAddMonoidHom.mapMatrix).range

/-- The adelic matrices in `TauCeti.GlobalNumberFields.principalMatrixProdSubgroup` are those whose
two components are the images of one matrix over `K`. -/
@[simp]
theorem mem_principalMatrixProdSubgroup {ι κ : Type*}
    {M : Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]} :
    M ∈ principalMatrixProdSubgroup K ι κ ↔
      ∃ q : Matrix ι κ K, (q.map (algebraMap K _), q.map (algebraMap K _)) = M :=
  Iff.rfl

/-- **The quotient of the adelic matrices by the matrices over `K` is compact**: it is the image of
the compact set of `TauCeti.GlobalNumberFields.exists_isCompact_forall_exists_add_map_mem`. -/
instance compactSpace_quotient_principalMatrixProdSubgroup (ι κ : Type*) :
    CompactSpace ((Matrix ι κ (InfiniteAdeleRing K) × Matrix ι κ 𝔸ᶠ[K]) ⧸
      principalMatrixProdSubgroup K ι κ) := by
  obtain ⟨C, hC, hcover⟩ := exists_isCompact_forall_exists_add_map_mem K ι κ
  refine ⟨Set.eq_univ_of_forall (fun x ↦ ?_) ▸ hC.image continuous_quot_mk⟩
  obtain ⟨M, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨q, hq⟩ := hcover M
  exact ⟨_, hq, QuotientAddGroup.mk_add_of_mem M (b := (q.map _, q.map _)) ⟨q, rfl⟩⟩

end TauCeti.GlobalNumberFields
