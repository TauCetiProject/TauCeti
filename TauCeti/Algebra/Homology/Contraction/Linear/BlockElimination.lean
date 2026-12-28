/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Span.Basic
public import TauCeti.Algebra.Homology.Contraction.Linear.Basic
import Mathlib.Tactic.Abel
import TauCeti.Data.Finsupp.MapDomain
import TauCeti.LinearAlgebra.Finsupp.LMapDomain
import TauCeti.LinearAlgebra.Finsupp.Unitriangular

/-!
# Block Gaussian elimination in a free differential module

Let `d` be a square-zero endomorphism of the free module `ι →₀ R` over a ring `R`, and let `K` and
`L` be disjoint sets of generators. The *pivot block* of `d` at `(K, L)`
(`LinearMap.blockEliminationPivot`) is the map `Z : (K →₀ R) → (L →₀ R)` sending a chain on `K` to
the `L`-coordinates of its boundary. When `Z` is bijective, all the generators of `K` and `L` can be
cancelled at once: `d` contracts onto the free module on the remaining generators
`B = (K ∪ L)ᶜ`, with the reduced differential

`d' w = d w - d (Z⁻¹ (d w)|_L)`

restricted to `B` (`LinearMap.blockElimination`). In matrix form, the coefficient of `j` in `d' w`
is the Schur complement `⟨d w, j⟩ - ⟨d (Z⁻¹ (d w)|_L), j⟩` of the block `Z`
(`LinearMap.blockElimination_apply`): the correction runs from `w` into `L`, back to `K` through
`Z⁻¹`, and out again by `d`.

The contraction (`LinearMap.blockEliminationContraction`) is a special one, with homotopy
`h z = Z⁻¹ (z|_L)`, read as a chain on `K` (`LinearMap.blockEliminationHomotopy`). It satisfies
`h² = 0` because `K` and `L` are disjoint, and `h d h = h` and `h d = id` on chains supported on `K`
because `Z` is bijective. With `d² = 0` this makes `d h + h d` an idempotent commuting with `d`,
whose complementary idempotent `ψ = 1 - (d h + h d)` kills the chains on `K` and has image in the
chains vanishing on `L`. The inclusion of the contraction is `ψ` on the chains on `B`, and its
projection is `ψ` followed by restriction to `B`. In particular `d'` squares to zero
(`LinearMap.blockElimination_comp_self`), and its homology is that of `d`
(`TauCeti.LinearContraction.homologyEquiv`). The construction is an instance of
`TauCeti.LinearSpecialContraction.ofHomotopy`.

With `K = {x}` and `L = {y}` this is the Gaussian elimination of a single pair joined by a unit
coefficient (`LinearMap.gaussianElimination`). The block form is what is needed when the pairs to
be cancelled are joined to one another as well, so that they cannot be cancelled one at a time
without tracking how each cancellation changes the others. A practical criterion for the
bijectivity of `Z` is triangularity: if `K` is finite and in bijection with `L` by `J`, the
coefficient of `J k` in `d k` is a unit, and the coefficient of `J k'` in `d k` vanishes for
`k' ≠ k` unless `k < k'` for a strict order `<` on `K`, then `Z` is bijective
(`LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt`, an instance of
`Finsupp.bijective_of_isUnit_of_lt`).

This is the algebraic step in Ozsváth, Stipsicz and Szabó's proof that the hat homology of a nice
Heegaard diagram is unchanged by nice isotopies and nice handle slides. There `K` and `L` are the
generators using the new intersection points created by the move, matched in pairs by the bigons
of the move, and the coefficients of the differential from `K` to `L` are unitriangular for an order
along the moved curve. They pass to the quotient of the complex by the acyclic subcomplex spanned
by `K` and `d K`. The contraction here instead gives the Schur-complement differential and the
homotopy equivalence directly on the free module on `(K ∪ L)ᶜ`, over any ring, without forming
the quotient.

## Main definitions

* `LinearMap.blockEliminationPivot`: the block `Z` of `d` from the chains on `K` to the
  coefficients on `L`.
* `LinearMap.blockEliminationHomotopy`: the homotopy `z ↦ Z⁻¹ (z|_L)`.
* `LinearMap.blockElimination`: the reduced differential on the free module on `(K ∪ L)ᶜ`.
* `LinearMap.blockEliminationContraction`: the special contraction of `d` onto it.

## Main results

* `LinearMap.blockElimination_apply`, `LinearMap.blockElimination_single_apply`: its coefficients
  are the Schur complements of `Z`.
* `LinearMap.blockElimination_apply_of_forall_eq_zero`: when `d` has no coefficients from `K` to
  the generators outside `K ∪ L`, it is the block of `d` at these generators.
* `LinearMap.blockElimination_apply_of_forall_right_eq_zero`: the same when `d` has no coefficients
  from the generators outside `K ∪ L` to `L`.
* `LinearMap.blockElimination_comp_self`: it squares to zero.
* `LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt`: a unitriangular pivot block is
  bijective.

## References

* P. Ozsváth, A. Stipsicz and Z. Szabó, *Combinatorial Heegaard Floer homology and nice Heegaard
  diagrams*, Adv. Math. **231** (2012), [arXiv:0912.0830](https://arxiv.org/abs/0912.0830),
  §7.1 (Lemmas 7.3 and 7.4, Lemma 7.5 and Proposition 7.6).
* D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16 (2007),
  Lemma 4.2 (Gaussian elimination).
-/

public section

open Finsupp

namespace LinearMap

variable {R ι : Type*} [Ring R] (d : Module.End R (ι →₀ R)) (K L : Set ι)

/-- The **pivot block** of `d` at the sets of generators `K` and `L`: the linear map sending a chain
supported on `K` to the coefficients of its boundary on `L`. -/
noncomputable def blockEliminationPivot : (K →₀ R) →ₗ[R] (L →₀ R) :=
  lsubtypeDomain L ∘ₗ d ∘ₗ lmapDomain R R ((↑) : K → ι)

variable {d K L}

/-- The pivot block sends a chain `w` on `K` to the coefficients on `L` of the boundary of `w`. -/
@[simp]
theorem blockEliminationPivot_apply (w : K →₀ R) :
    d.blockEliminationPivot K L w = (d (w.mapDomain (↑))).subtypeDomain (· ∈ L) := by
  simp [blockEliminationPivot, lsubtypeDomain_apply]

/-- The coefficient of `l` in the image of the chain `a • k` under the pivot block is the
coefficient of `l` in `d k`, multiplied on the left by `a`. -/
theorem blockEliminationPivot_single_apply (k : K) (a : R) (l : L) :
    d.blockEliminationPivot K L (Finsupp.single k a) l = a * d (Finsupp.single (k : ι) 1) l := by
  rw [blockEliminationPivot_apply, subtypeDomain_apply, mapDomain_single, ← smul_single_one,
    map_smul, smul_apply, smul_eq_mul]

/-- The homotopy `z ↦ Z⁻¹ (z|_L)` of block Gaussian elimination, where `Z` is the pivot block: it
sends `z` to the chain on `K` whose boundary has the same coefficients on `L` as `z`. -/
noncomputable def blockEliminationHomotopy
    (hZ : Function.Bijective (d.blockEliminationPivot K L)) : Module.End R (ι →₀ R) :=
  lmapDomain R R ((↑) : K → ι) ∘ₗ (LinearEquiv.ofBijective _ hZ).symm.toLinearMap ∘ₗ
    lsubtypeDomain L

/-- The **reduced differential** of block Gaussian elimination: on the free module on the generators
outside `K ∪ L`, it is `w ↦ d w - d (h (d w))`, where `h` is the homotopy
`z ↦ Z⁻¹ (z|_L)` and `Z` is the pivot block, restricted to these generators. -/
noncomputable def blockElimination (hZ : Function.Bijective (d.blockEliminationPivot K L)) :
    Module.End R (((K ∪ L)ᶜ : Set ι) →₀ R) :=
  lsubtypeDomain _ ∘ₗ (d - d ∘ₗ blockEliminationHomotopy hZ ∘ₗ d) ∘ₗ
    lmapDomain R R ((↑) : ((K ∪ L)ᶜ : Set ι) → ι)

variable (hZ : Function.Bijective (d.blockEliminationPivot K L))

/-- The homotopy of block Gaussian elimination sends `z` to `Z⁻¹ (z|_L)`, read as a chain on `K`. -/
@[simp]
theorem blockEliminationHomotopy_apply (z : ι →₀ R) :
    blockEliminationHomotopy hZ z =
      ((LinearEquiv.ofBijective _ hZ).symm (z.subtypeDomain (· ∈ L))).mapDomain (↑) := by
  simp [blockEliminationHomotopy, lsubtypeDomain_apply]

/-- The coefficient of a generator `j` in the reduced differential of a chain `w`: the coefficient
of `j` in `d w`, corrected by the boundary of the chain on `K` that the pivot block sends to the
coefficients of `d w` on `L`. -/
theorem blockElimination_apply (w : ((K ∪ L)ᶜ : Set ι) →₀ R) (j : ((K ∪ L)ᶜ : Set ι)) :
    blockElimination hZ w j =
      d (w.mapDomain (↑)) j -
        d (((LinearEquiv.ofBijective _ hZ).symm
          ((d (w.mapDomain (↑))).subtypeDomain (· ∈ L))).mapDomain (↑)) j := by
  simp [blockElimination, lsubtypeDomain_apply]

/-- The coefficients of the reduced differential on a generator are the **Schur complements**
`⟨d i, j⟩ - ⟨d (Z⁻¹ (d i)|_L), j⟩` of the pivot block `Z`. -/
@[simp]
theorem blockElimination_single_apply (i j : ((K ∪ L)ᶜ : Set ι)) (a : R) :
    blockElimination hZ (Finsupp.single i a) j =
      d (Finsupp.single (i : ι) a) j -
        d (((LinearEquiv.ofBijective _ hZ).symm
          ((d (Finsupp.single (i : ι) a)).subtypeDomain (· ∈ L))).mapDomain (↑)) j := by
  rw [blockElimination_apply, mapDomain_single]

/-! ### No coefficients from `K` to the remaining generators -/

section NoReturn

/-- **The correction term vanishes when `d` has no coefficients from `K` to the generators outside
`K ∪ L`**: the reduced differential is then the block of `d` at the remaining generators. -/
theorem blockElimination_apply_of_forall_eq_zero
    (h : ∀ k ∈ K, ∀ j ∈ (K ∪ L)ᶜ, d (Finsupp.single k 1) j = 0)
    (w : ((K ∪ L)ᶜ : Set ι) →₀ R) (j : ((K ∪ L)ᶜ : Set ι)) :
    blockElimination hZ w j = d (w.mapDomain (↑)) j := by
  rw [blockElimination_apply, d.apply_mapDomain_subtype_eq_zero fun k hk ↦ h k hk j j.property,
    sub_zero]

end NoReturn

/-! ### No coefficients from the remaining generators to `L` -/

section NoArrival

/-- When `d` has no coefficients from the generators outside `K ∪ L` to `L`, the boundary of a chain
on the remaining generators has no coefficients on `L`. -/
private theorem subtypeDomain_d_mapDomain_compl_eq_zero
    (h : ∀ i ∈ (K ∪ L)ᶜ, ∀ l ∈ L, d (Finsupp.single i 1) l = 0) (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    (d (w.mapDomain (↑))).subtypeDomain (· ∈ L) = 0 := by
  ext l
  rw [subtypeDomain_apply,
    d.apply_mapDomain_subtype_eq_zero fun i hi ↦ h i hi l l.property, _root_.zero_apply]

/-- **The correction term vanishes when `d` has no coefficients from the generators outside `K ∪ L`
to `L`**: the reduced differential is then the block of `d` at the remaining generators. -/
theorem blockElimination_apply_of_forall_right_eq_zero
    (h : ∀ i ∈ (K ∪ L)ᶜ, ∀ l ∈ L, d (Finsupp.single i 1) l = 0)
    (w : ((K ∪ L)ᶜ : Set ι) →₀ R) (j : ((K ∪ L)ᶜ : Set ι)) :
    blockElimination hZ w j = d (w.mapDomain (↑)) j := by
  rw [blockElimination_apply, subtypeDomain_d_mapDomain_compl_eq_zero h, map_zero, mapDomain_zero,
    map_zero, _root_.zero_apply, sub_zero]

end NoArrival

/-! ### The contraction -/

section Contraction

variable (d) in
/-- The complementary idempotent `1 - (d h + h d)` of block Gaussian elimination. -/
private noncomputable def complement : Module.End R (ι →₀ R) :=
  LinearMap.id - (d ∘ₗ blockEliminationHomotopy hZ + blockEliminationHomotopy hZ ∘ₗ d)

private theorem complement_apply (z : ι →₀ R) :
    complement d hZ z =
      z - d (blockEliminationHomotopy hZ z) - blockEliminationHomotopy hZ (d z) := by
  simp [complement, sub_sub]

/-- The boundary of the chain `Z⁻¹ v` on `K` has coefficients `v` on `L`. -/
private theorem subtypeDomain_d_mapDomain_symm (v : L →₀ R) :
    (d (((LinearEquiv.ofBijective _ hZ).symm v).mapDomain (↑))).subtypeDomain (· ∈ L) = v := by
  rw [← blockEliminationPivot_apply, LinearEquiv.apply_ofBijective_symm_apply]

private theorem homotopy_mapDomain_left (hKL : Disjoint K L) (w : K →₀ R) :
    blockEliminationHomotopy hZ (w.mapDomain (↑)) = 0 := by
  rw [blockEliminationHomotopy_apply, subtypeDomain_mapDomain_of_disjoint hKL, map_zero,
    mapDomain_zero]

private theorem homotopy_homotopy (hKL : Disjoint K L) (z : ι →₀ R) :
    blockEliminationHomotopy hZ (blockEliminationHomotopy hZ z) = 0 := by
  rw [blockEliminationHomotopy_apply hZ z, homotopy_mapDomain_left hZ hKL]

private theorem homotopy_d_homotopy (z : ι →₀ R) :
    blockEliminationHomotopy hZ (d (blockEliminationHomotopy hZ z)) =
      blockEliminationHomotopy hZ z := by
  rw [blockEliminationHomotopy_apply hZ z, blockEliminationHomotopy_apply,
    subtypeDomain_d_mapDomain_symm]

/-- On a chain supported on `K`, the homotopy undoes the boundary. -/
private theorem homotopy_d_mapDomain_left (w : K →₀ R) :
    blockEliminationHomotopy hZ (d (w.mapDomain (↑))) = w.mapDomain (↑) := by
  rw [blockEliminationHomotopy_apply, ← blockEliminationPivot_apply,
    LinearEquiv.ofBijective_symm_apply_apply]

private theorem homotopy_mapDomain_compl (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    blockEliminationHomotopy hZ (w.mapDomain (↑)) = 0 := by
  rw [blockEliminationHomotopy_apply,
    subtypeDomain_mapDomain_of_disjoint (disjoint_compl_left.mono_right Set.subset_union_right),
    map_zero, mapDomain_zero]

private theorem subtypeDomain_homotopy (z : ι →₀ R) :
    (blockEliminationHomotopy hZ z).subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) = 0 := by
  rw [blockEliminationHomotopy_apply,
    subtypeDomain_mapDomain_of_disjoint (disjoint_compl_right.mono_left Set.subset_union_left)]

variable (hd : d ∘ₗ d = 0) (hKL : Disjoint K L)

include hKL in
private theorem subtypeDomain_complement (z : ι →₀ R) :
    (complement d hZ z).subtypeDomain (· ∈ L) = 0 := by
  rw [complement_apply, subtypeDomain_sub, subtypeDomain_sub, blockEliminationHomotopy_apply hZ z,
    subtypeDomain_d_mapDomain_symm, blockEliminationHomotopy_apply,
    subtypeDomain_mapDomain_of_disjoint hKL, sub_self, zero_sub, neg_eq_zero]

include hKL in
private theorem complement_mapDomain_left (w : K →₀ R) :
    complement d hZ (w.mapDomain (↑)) = 0 := by
  rw [complement_apply, homotopy_mapDomain_left hZ hKL, homotopy_d_mapDomain_left, map_zero]
  abel

include hKL in
/-- The complementary idempotent kills the part of its image off the generators outside `K ∪ L`,
which is a chain on `K`. -/
private theorem complement_sub_mapDomain_subtypeDomain (z : ι →₀ R) :
    complement d hZ (complement d hZ z -
      ((complement d hZ z).subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι))).mapDomain (↑)) = 0 := by
  rw [← eq_sub_of_add_eq' (mapDomain_subtypeDomain_compl_union_add_mapDomain_subtypeDomain
    (s := K) (subtypeDomain_complement hZ hKL z)), complement_mapDomain_left hZ hKL]

variable (d K L) in
/-- **Block Gaussian elimination.** If `d` squares to zero, `K` and `L` are disjoint sets of
generators and the pivot block `Z` of `d` from the chains on `K` to the coefficients on `L` is
bijective, then `d` contracts onto its reduced differential on the free module on the generators
outside `K ∪ L`, by a special contraction with homotopy `z ↦ Z⁻¹ (z|_L)`. -/
noncomputable def blockEliminationContraction :
    TauCeti.LinearSpecialContraction d (blockElimination hZ) := by
  refine .ofHomotopy d (blockEliminationHomotopy hZ)
    (lmapDomain R R ((↑) : ((K ∪ L)ᶜ : Set ι) → ι)) (lsubtypeDomain _) hd
    (LinearMap.ext (homotopy_homotopy hZ hKL)) (LinearMap.ext (homotopy_d_homotopy hZ))
    (LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun w ↦ ?_) (LinearMap.ext fun z ↦ ?_)
    (LinearMap.ext fun z ↦ ?_)
  · rw [comp_apply, lmapDomain_apply, lsubtypeDomain_apply, subtypeDomain_mapDomain_subtype,
      id_apply]
  · rw [comp_apply, lmapDomain_apply, homotopy_mapDomain_compl, LinearMap.zero_apply]
  · rw [comp_apply, lsubtypeDomain_apply, subtypeDomain_homotopy, LinearMap.zero_apply]
  · exact complement_sub_mapDomain_subtypeDomain hZ hKL z

/-- The homotopy of block Gaussian elimination is `z ↦ Z⁻¹ (z|_L)`. -/
@[simp]
theorem blockEliminationContraction_homotopy :
    (blockEliminationContraction d K L hZ hd hKL).homotopy = blockEliminationHomotopy hZ := by
  rw [blockEliminationContraction, TauCeti.LinearSpecialContraction.ofHomotopy_homotopy]

/-- The inclusion of block Gaussian elimination corrects a chain `w` on the remaining generators by
a chain on `K`, so that the coefficients of its boundary on `L` vanish. -/
@[simp]
theorem blockEliminationContraction_incl_apply (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).incl w =
      w.mapDomain (↑) - ((LinearEquiv.ofBijective _ hZ).symm
        ((d (w.mapDomain (↑))).subtypeDomain (· ∈ L))).mapDomain (↑) := by
  rw [blockEliminationContraction, TauCeti.LinearSpecialContraction.ofHomotopy_incl,
    LinearMap.comp_apply, lmapDomain_apply, ← complement.eq_def, complement_apply,
    homotopy_mapDomain_compl, map_zero, sub_zero, blockEliminationHomotopy_apply]

/-- The projection of block Gaussian elimination removes from a chain `z` the boundary of the chain
on `K` that cancels its coefficients on `L`, and restricts to the remaining generators. -/
@[simp]
theorem blockEliminationContraction_proj_apply (z : ι →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).proj z =
      z.subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) -
        (d (((LinearEquiv.ofBijective _ hZ).symm
          (z.subtypeDomain (· ∈ L))).mapDomain (↑))).subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) := by
  rw [blockEliminationContraction, TauCeti.LinearSpecialContraction.ofHomotopy_proj,
    LinearMap.comp_apply, lsubtypeDomain_apply, ← complement.eq_def, complement_apply,
    subtypeDomain_sub, subtypeDomain_sub, subtypeDomain_homotopy, sub_zero,
    blockEliminationHomotopy_apply]

/-- When `d` has no coefficients from `K` to the generators outside `K ∪ L`, the projection of block
Gaussian elimination restricts a chain to these generators. -/
theorem blockEliminationContraction_proj_apply_of_forall_eq_zero
    (h : ∀ k ∈ K, ∀ j ∈ (K ∪ L)ᶜ, d (Finsupp.single k 1) j = 0) (z : ι →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).proj z =
      z.subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) := by
  ext j
  rw [blockEliminationContraction_proj_apply, sub_apply, sub_eq_self, subtypeDomain_apply]
  exact d.apply_mapDomain_subtype_eq_zero (fun k hk ↦ h k hk j j.property) _

/-- When `d` has no coefficients from the generators outside `K ∪ L` to `L`, the inclusion of block
Gaussian elimination is the inclusion of the chains on these generators. -/
theorem blockEliminationContraction_incl_apply_of_forall_right_eq_zero
    (h : ∀ i ∈ (K ∪ L)ᶜ, ∀ l ∈ L, d (Finsupp.single i 1) l = 0) (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).incl w = w.mapDomain (↑) := by
  rw [blockEliminationContraction_incl_apply, subtypeDomain_d_mapDomain_compl_eq_zero h, map_zero,
    mapDomain_zero, sub_zero]

include hd hKL in
/-- The reduced differential of block Gaussian elimination squares to zero. -/
theorem blockElimination_comp_self : blockElimination hZ ∘ₗ blockElimination hZ = 0 :=
  (blockEliminationContraction d K L hZ hd hKL).dN_comp_dN_eq_zero hd

end Contraction

/-! ### Unitriangular pivot blocks -/

/-- **A unitriangular pivot block is bijective.** Let `K` be a finite set of generators in
bijection with `L` by `J`, and `r` a strict order on `K`. If the coefficient of `J k` in `d k` is a
unit for every `k`, and the coefficient of `J k'` in `d k` vanishes for `k' ≠ k` unless `r k k'`,
then the pivot block of `d` at `(K, L)` is bijective. -/
theorem bijective_blockEliminationPivot_of_isUnit_of_lt {r : K → K → Prop} [IsTrans K r]
    [Std.Irrefl r] [Finite K] (J : K ≃ L)
    (hunit : ∀ k : K, IsUnit (d (Finsupp.single (k : ι) 1) (J k)))
    (hlt : ∀ k k' : K, k ≠ k' → d (Finsupp.single (k : ι) 1) (J k') ≠ 0 → r k k') :
    Function.Bijective (d.blockEliminationPivot K L) :=
  Finsupp.bijective_of_isUnit_of_lt J
    (fun k ↦ by simpa only [blockEliminationPivot_single_apply, one_mul] using hunit k)
    (fun k k' hk ↦ by simpa only [blockEliminationPivot_single_apply, one_mul] using hlt k k' hk)

end LinearMap
