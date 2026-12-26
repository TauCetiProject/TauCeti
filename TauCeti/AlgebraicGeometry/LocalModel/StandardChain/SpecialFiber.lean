/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Fibers
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.BaseChange
public import TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Strata
import TauCeti.Topology.Irreducible

/-!
# The special fibre of the standard chain incidence scheme in quotient rank one

Let `a : Fin r → Fin h` be strictly increasing with `r ≥ 1`, let `O` be a commutative ring and
`π ∈ O`. This file describes the fibres over `π = 0` of the incidence scheme
`TauCeti.AlgebraicGeometry.standardChainScheme O π 1 a` of a standard periodic lattice chain, in
quotient rank one. Let `K` be an `O`-algebra in which `π` becomes `0`, and let `Y` be the base
change of the incidence scheme to `K`. For a local ring `O` and `π` in the maximal ideal, `Y` can be
the special fibre, or its base change to an algebraic closure of the residue field.

Let `Z_i` be the closed subset `TauCeti.AlgebraicGeometry.standardChainZeroLocus π a i` of the
incidence scheme, where the `i`th kernel contains the basis vectors not rescaled by the `i`th
transition. If `K` is a domain, then the preimages of the `Z_i` are the irreducible components of
`Y`, so there are `r` of them. The intersection of any nonempty set of components is irreducible,
and different sets have different intersections. If `K` is a field, then the intersection of `m ≥ 1`
components has dimension `h - m`. The components are cut out over `O`, so extending the field `K`
neither splits nor merges them.

For the full chain over a discrete valuation ring with uniformizer `π`, this is the Drinfeld case:
the special fibre of the Iwahori local model of `GL_h` with one-dimensional quotients has `h`
irreducible components, all of dimension `h - 1`.

The proof identifies `Y` with the incidence scheme over `K` for the parameter `0`, which is treated
in `TauCeti.AlgebraicGeometry.LocalModel.StandardChain.Strata`.

## Main results

* `TauCeti.AlgebraicGeometry.standardChainSchemeBaseChangeHom_apply_mem_standardChainZeroLocus_iff`:
  the formation of the `Z_i` commutes with base change.
* `TauCeti.AlgebraicGeometry.irreducibleComponents_eq_range_preimage_standardChainZeroLocus`,
  `TauCeti.AlgebraicGeometry.ncard_irreducibleComponents_of_isPullback_standardChainScheme_one`,
  `TauCeti.AlgebraicGeometry.isPureDimensional_of_isPullback_standardChainScheme_one`: the
  irreducible components of a fibre over `π = 0`, their number and their dimension.
* `TauCeti.AlgebraicGeometry.isIrreducible_biInter_preimage_standardChainZeroLocus`,
  `TauCeti.AlgebraicGeometry.biInter_preimage_standardChainZeroLocus_subset_iff`,
  `TauCeti.AlgebraicGeometry.topologicalKrullDim_biInter_preimage_standardChainZeroLocus`: the
  intersections of components, their inclusions and their dimensions.
* `TauCeti.AlgebraicGeometry.ncard_irreducibleComponents_specialFiber_standardChainScheme_one`,
  `TauCeti.AlgebraicGeometry.isPureDimensional_specialFiber_standardChainScheme_one`: the case of
  the special fibre over a local ring.

## References

* U. Görtz, *On the flatness of models of certain Shimura varieties of PEL-type*, Math. Ann. 321
  (2001), §4.
* M. Rapoport, Th. Zink, *On the Drinfeld moduli problem of p-divisible groups*, Camb. J. Math. 5
  (2017), [arXiv:1408.4071](https://arxiv.org/abs/1408.4071), for the special fibre in the Drinfeld
  case.
-/

public section

universe u

open CategoryTheory _root_.AlgebraicGeometry IsLocalRing

namespace TauCeti.AlgebraicGeometry

variable {h r : ℕ} {O : Type u} [CommRing O] {π : O} {a : Fin r → Fin h}

/-- The zero loci of the transitions are compatible with base change. -/
@[simp]
theorem standardChainSchemeBaseChangeHom_apply_mem_standardChainZeroLocus_iff {O' : Type u}
    [CommRing O'] [Algebra O O'] {π' : O'} (hπ : algebraMap O O' π = π') {i : Fin r}
    {x : (standardChainScheme O' π' 1 a).left} :
    standardChainSchemeBaseChangeHom 1 a hπ x ∈ standardChainZeroLocus π a i ↔
      x ∈ standardChainZeroLocus π' a i := by
  have hsingle (k : Fin h) : (Algebra.linearMap O O').compLeft (Fin h) ∘
      (fun _ : Fin 1 ↦ Pi.single k 1) = fun _ ↦ Pi.single k 1 := by
    ext _ l
    rcases eq_or_ne l k with rfl | hl <;> simp [*]
  rw [mem_standardChainZeroLocus_iff, mem_standardChainZeroLocus_iff]
  refine forall₂_congr fun k _ ↦ not_congr ?_
  rw [← Scheme.Hom.comp_apply, standardChainSchemeBaseChangeHom_π, Scheme.Hom.comp_apply,
    ← Scheme.Hom.mem_preimage, IsBaseChange.grassmannianSchemeHom_preimage_opensRange_chartι,
    hsingle]

/-! ### Fibres over `π = 0` -/

section Fiber

/-- A fibre over `π = 0` is homeomorphic to the incidence scheme for the parameter `0`, compatibly
with the zero loci. -/
private theorem exists_homeomorph {K : Type u} [CommRing K] [Algebra O K] {Y : Scheme.{u}}
    {f : Y ⟶ (standardChainScheme O π 1 a).left} {g : Y ⟶ Spec (.of K)}
    (hπ : algebraMap O K π = 0)
    (hY : IsPullback f g (standardChainScheme O π 1 a).hom
      (Spec.map (CommRingCat.ofHom (algebraMap O K)))) :
    ∃ e : Y ≃ₜ (standardChainScheme K 0 1 a).left, ∀ i,
      f ⁻¹' standardChainZeroLocus π a i = e ⁻¹' standardChainZeroLocus (0 : K) a i := by
  let e := hY.isoIsPullback _ _ (isPullback_standardChainSchemeBaseChangeHom 1 a hπ)
  refine ⟨e.hom.homeomorph, fun i ↦ Set.ext fun y ↦ ?_⟩
  have hf : e.hom ≫ standardChainSchemeBaseChangeHom 1 a hπ = f := hY.isoIsPullback_hom_fst _ _ _
  rw [Set.mem_preimage, Set.mem_preimage, ← hf, Scheme.Hom.comp_apply, SetLike.mem_coe,
    standardChainSchemeBaseChangeHom_apply_mem_standardChainZeroLocus_iff,
    Scheme.Hom.homeomorph_apply, SetLike.mem_coe]

variable {S : Set (Fin r)} {Y : Scheme.{u}}
  {f : Y ⟶ (standardChainScheme O π 1 a).left}

section Domain

variable {K : Type u} [CommRing K] [IsDomain K] [Algebra O K] {g : Y ⟶ Spec (.of K)}
  (hπ : algebraMap O K π = 0)
  (hY : IsPullback f g (standardChainScheme O π 1 a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O K)))) (ha : StrictMono a)
include hπ hY ha

/-- In a fibre over `π = 0`, the intersection of any nonempty family of the zero loci of the
transitions is irreducible, in particular nonempty. -/
theorem isIrreducible_biInter_preimage_standardChainZeroLocus (hS₀ : S.Nonempty) :
    IsIrreducible (⋂ i ∈ S, f ⁻¹' standardChainZeroLocus π a i) := by
  obtain ⟨e, he⟩ := exists_homeomorph hπ hY
  simp only [he, ← Set.preimage_iInter]
  have h := isIrreducible_biInter_standardChainZeroLocus (O := K) ha hS₀
  exact h.preimage e.isOpenEmbedding (by rw [e.range_coe, Set.inter_univ]; exact h.nonempty)

/-- In a fibre over `π = 0`, the intersection of the zero loci with index in `S` is contained in the
`j`th zero locus exactly when `j ∈ S`. -/
theorem biInter_preimage_standardChainZeroLocus_subset_iff (hS₀ : S.Nonempty) {j : Fin r} :
    ⋂ i ∈ S, f ⁻¹' standardChainZeroLocus π a i ⊆ f ⁻¹' standardChainZeroLocus π a j ↔ j ∈ S := by
  obtain ⟨e, he⟩ := exists_homeomorph hπ hY
  simp only [he, ← Set.preimage_iInter]
  rw [e.surjective.preimage_subset_preimage_iff,
    biInter_standardChainZeroLocus_subset_iff ha hS₀]

/-- **The irreducible components of the fibres over `π = 0`.** They are the preimages of the zero
loci of the transitions of the chain. -/
theorem irreducibleComponents_eq_range_preimage_standardChainZeroLocus [NeZero r] :
    irreducibleComponents Y = Set.range fun i ↦ f ⁻¹' standardChainZeroLocus π a i := by
  obtain ⟨e, he⟩ := exists_homeomorph hπ hY
  have := (e.surjective.bijOn_preimage_irreducibleComponents e.continuous fun Z hZ ↦
    hZ.1.preimage e.isOpenEmbedding
      (by rw [e.range_coe, Set.inter_univ]; exact hZ.1.nonempty)).image_eq
  rw [← this, irreducibleComponents_standardChainScheme_zero_one_left ha, ← Set.range_comp]
  exact congrArg _ (funext fun i ↦ (he i).symm)

/-- A fibre over `π = 0` has as many irreducible components as the chain has lattices in a
period. -/
theorem ncard_irreducibleComponents_of_isPullback_standardChainScheme_one [NeZero r] :
    (irreducibleComponents Y).ncard = r := by
  obtain ⟨e, -⟩ := exists_homeomorph hπ hY
  rw [← Nat.card_coe_set_eq, Nat.card_congr e.irreducibleComponentsEquiv, Nat.card_coe_set_eq,
    ncard_irreducibleComponents_standardChainScheme_zero_one_left ha]

end Domain

variable {K : Type u} [Field K] [Algebra O K] {g : Y ⟶ Spec (.of K)} (hπ : algebraMap O K π = 0)
  (hY : IsPullback f g (standardChainScheme O π 1 a).hom
    (Spec.map (CommRingCat.ofHom (algebraMap O K)))) (ha : StrictMono a)
include hπ hY ha

/-- In a fibre over `π = 0` over a field, the intersection of `m ≥ 1` of the irreducible components
has dimension `h - m`. -/
theorem topologicalKrullDim_biInter_preimage_standardChainZeroLocus (hS₀ : S.Nonempty) :
    topologicalKrullDim ↥(⋂ i ∈ S, f ⁻¹' standardChainZeroLocus π a i) = (h - S.ncard : ℕ) := by
  obtain ⟨e, he⟩ := exists_homeomorph hπ hY
  have hS : ⋂ i ∈ S, f ⁻¹' standardChainZeroLocus π a i =
      e ⁻¹' ⋂ i ∈ S, standardChainZeroLocus (0 : K) a i := by
    simp only [he, ← Set.preimage_iInter]
  rw [hS, e.isEmbedding.topologicalKrullDim_preimage, e.range_coe, Set.inter_univ,
    topologicalKrullDim_biInter_standardChainZeroLocus ha hS₀]

/-- A fibre over `π = 0` over a field is pure of dimension `h - 1`. -/
theorem isPureDimensional_of_isPullback_standardChainScheme_one [NeZero r] :
    IsPureDimensional (h - 1) Y := by
  obtain ⟨e, -⟩ := exists_homeomorph hπ hY
  exact e.isPureDimensional_iff.2 (isPureDimensional_standardChainScheme_zero_one_left ha)

end Fiber

/-! ### The special fibre -/

section SpecialFiber

variable [IsLocalRing O] [NeZero r]

/-- **The number of components of the special fibre.** Over a local ring with `π` in its maximal
ideal, the special fibre of the incidence scheme in quotient rank one has as many irreducible
components as the chain has lattices in a period; these are `h` components for the full chain. -/
theorem ncard_irreducibleComponents_specialFiber_standardChainScheme_one
    (hπ : π ∈ maximalIdeal O) (ha : StrictMono a) :
    (irreducibleComponents (specialFiber O (standardChainScheme O π 1 a).hom).left).ncard = r :=
  ncard_irreducibleComponents_of_isPullback_standardChainScheme_one
    ((residue_eq_zero_iff π).2 hπ) (isPullback_specialFiber _ _) ha

/-- **The dimension of the special fibre.** Over a local ring with `π` in its maximal ideal, every
irreducible component of the special fibre of the incidence scheme in quotient rank one has
dimension `h - 1`. -/
theorem isPureDimensional_specialFiber_standardChainScheme_one
    (hπ : π ∈ maximalIdeal O) (ha : StrictMono a) :
    IsPureDimensional (h - 1) (specialFiber O (standardChainScheme O π 1 a).hom).left :=
  isPureDimensional_of_isPullback_standardChainScheme_one
    ((residue_eq_zero_iff π).2 hπ) (isPullback_specialFiber _ _) ha

end SpecialFiber

end TauCeti.AlgebraicGeometry
