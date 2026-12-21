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
(`TauCeti.LinearContraction.homologyEquiv`).

With `K = {x}` and `L = {y}` this is the Gaussian elimination of a single pair joined by a unit
coefficient (`LinearMap.gaussianElimination`). The block form is what is needed when the pairs to
be cancelled are joined to one another as well, so that they cannot be cancelled one at a time
without tracking how each cancellation changes the others. A practical criterion for the
bijectivity of `Z` is triangularity: if `K` is finite and in bijection with `L` by `J`, the
coefficient of `J k` in `d k` is a unit, and the coefficient of `J k'` in `d k` vanishes for
`k' ≠ k` unless `k < k'` for a strict order `<` on `K`, then `Z` is bijective
(`LinearMap.bijective_blockEliminationPivot_of_isUnit_of_lt`).

This is the algebraic step in Ozsváth, Stipsicz and Szabó's proof that the hat homology of a nice
Heegaard diagram is unchanged by nice isotopies and nice handle slides. There `K` and `L` are the
generators using the new intersection points created by the move, matched in pairs by the bigons
of the move, and the coefficients of the differential from `K` to `L` are unitriangular for an order
along the moved curve. They describe the quotient of the complex by the acyclic subcomplex spanned
by `K` and `d K`, whose matrix is the Schur complement above, and show that it is chain homotopy
equivalent to the whole complex. The contraction here gives both statements at once, over any ring.

## Main definitions

* `LinearMap.blockEliminationPivot`: the block `Z` of `d` from the chains on `K` to the
  coefficients on `L`.
* `LinearMap.blockEliminationHomotopy`: the homotopy `z ↦ Z⁻¹ (z|_L)`.
* `LinearMap.blockElimination`: the reduced differential on the free module on `(K ∪ L)ᶜ`.
* `LinearMap.blockEliminationContraction`: the special contraction of `d` onto it.

## Main results

* `LinearMap.blockElimination_apply`: its coefficients are the Schur complements of `Z`.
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
theorem blockEliminationPivot_apply (w : K →₀ R) (l : L) :
    d.blockEliminationPivot K L w l = d (w.mapDomain (↑)) l := by
  simp [blockEliminationPivot, lsubtypeDomain_apply]

/-- The coefficient of `l` in the image of the chain `a • k` under the pivot block is the
coefficient of `l` in `d k`, multiplied on the left by `a`. -/
theorem blockEliminationPivot_single_apply (k : K) (a : R) (l : L) :
    d.blockEliminationPivot K L (Finsupp.single k a) l = a * d (Finsupp.single (k : ι) 1) l := by
  rw [blockEliminationPivot_apply, mapDomain_single, ← smul_single_one, map_smul, smul_apply,
    smul_eq_mul]

/-- The pivot block of `d` as a linear equivalence, when it is bijective. -/
noncomputable def blockEliminationPivotEquiv
    (hZ : Function.Bijective (d.blockEliminationPivot K L)) : (K →₀ R) ≃ₗ[R] (L →₀ R) :=
  LinearEquiv.ofBijective _ hZ

/-- The linear equivalence of a bijective pivot block is the pivot block. -/
@[simp]
theorem coe_blockEliminationPivotEquiv (hZ : Function.Bijective (d.blockEliminationPivot K L)) :
    ⇑(blockEliminationPivotEquiv hZ) = d.blockEliminationPivot K L :=
  (rfl)

/-- The homotopy `z ↦ Z⁻¹ (z|_L)` of block Gaussian elimination, where `Z` is the pivot block: it
sends `z` to the chain on `K` whose boundary has the same coefficients on `L` as `z`. -/
noncomputable def blockEliminationHomotopy
    (hZ : Function.Bijective (d.blockEliminationPivot K L)) : Module.End R (ι →₀ R) :=
  lmapDomain R R ((↑) : K → ι) ∘ₗ (blockEliminationPivotEquiv hZ).symm.toLinearMap ∘ₗ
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
      ((blockEliminationPivotEquiv hZ).symm (z.subtypeDomain (· ∈ L))).mapDomain (↑) := by
  simp [blockEliminationHomotopy, lsubtypeDomain_apply]

/-- The coefficient of a generator `j` in the reduced differential of a chain `w`: the coefficient
of `j` in `d w`, corrected by the boundary of the chain on `K` that the pivot block sends to the
coefficients of `d w` on `L`. -/
theorem blockElimination_apply (w : ((K ∪ L)ᶜ : Set ι) →₀ R) (j : ((K ∪ L)ᶜ : Set ι)) :
    blockElimination hZ w j =
      d (w.mapDomain (↑)) j -
        d (((blockEliminationPivotEquiv hZ).symm
          ((d (w.mapDomain (↑))).subtypeDomain (· ∈ L))).mapDomain (↑)) j := by
  simp [blockElimination, lsubtypeDomain_apply]

/-! ### The contraction -/

section Contraction

/-- A chain with no coefficients on `L` is the sum of its parts on `(K ∪ L)ᶜ` and on `K`. -/
private theorem eq_mapDomain_add_mapDomain (hKL : Disjoint K L) {v : ι →₀ R}
    (hv : v.subtypeDomain (· ∈ L) = 0) :
    v = (v.subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι))).mapDomain (↑) +
      (v.subtypeDomain (· ∈ K)).mapDomain (↑) := by
  classical
  ext i
  rw [mapDomain_subtypeDomain_eq_filter, mapDomain_subtypeDomain_eq_filter, add_apply]
  by_cases hiL : i ∈ L
  · have hvi : v i = 0 := by simpa using congr($hv ⟨i, hiL⟩)
    have hiK : i ∉ K := fun hiK ↦ Set.disjoint_left.1 hKL hiK hiL
    simp [hiL, hiK, hvi]
  · by_cases hiK : i ∈ K <;> simp [hiL, hiK]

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
    (d (((blockEliminationPivotEquiv hZ).symm v).mapDomain (↑))).subtypeDomain (· ∈ L) = v := by
  have := (blockEliminationPivotEquiv hZ).apply_symm_apply v
  rwa [coe_blockEliminationPivotEquiv, blockEliminationPivot, coe_comp, coe_comp,
    Function.comp_apply, Function.comp_apply, lmapDomain_apply, lsubtypeDomain_apply] at this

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
  have h := (blockEliminationPivotEquiv hZ).symm_apply_apply w
  rw [coe_blockEliminationPivotEquiv, blockEliminationPivot, coe_comp, coe_comp,
    Function.comp_apply, Function.comp_apply, lmapDomain_apply, lsubtypeDomain_apply] at h
  rw [blockEliminationHomotopy_apply, h]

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
private theorem complement_homotopy (z : ι →₀ R) :
    complement d hZ (blockEliminationHomotopy hZ z) = 0 := by
  rw [complement_apply, homotopy_homotopy hZ hKL, homotopy_d_homotopy, map_zero]
  abel

include hKL in
private theorem homotopy_complement (z : ι →₀ R) :
    blockEliminationHomotopy hZ (complement d hZ z) = 0 := by
  rw [complement_apply, map_sub, map_sub, homotopy_d_homotopy, homotopy_homotopy hZ hKL]
  abel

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

include hd

private theorem d_d (z : ι →₀ R) : d (d z) = 0 := congr($hd z)

private theorem complement_d (z : ι →₀ R) : complement d hZ (d z) = d (complement d hZ z) := by
  simp [complement_apply, d_d hd]

private theorem blockElimination_eq (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    blockElimination hZ w =
      (complement d hZ (d (w.mapDomain (↑)))).subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) := by
  simp [blockElimination, complement_apply, d_d hd, lsubtypeDomain_apply]

include hKL

private theorem complement_complement (z : ι →₀ R) :
    complement d hZ (complement d hZ z) = complement d hZ z := by
  rw [complement_apply hZ (complement d hZ z), homotopy_complement hZ hKL, ← complement_d hZ hd,
    homotopy_complement hZ hKL, map_zero]
  abel

private theorem complement_mapDomain_subtypeDomain_complement (z : ι →₀ R) :
    complement d hZ (((complement d hZ z).subtypeDomain
      (· ∈ ((K ∪ L)ᶜ : Set ι))).mapDomain (↑)) = complement d hZ z := by
  have h := congr(complement d hZ $(eq_mapDomain_add_mapDomain hKL
    (subtypeDomain_complement hZ hKL z)))
  rwa [complement_complement hZ hd hKL, map_add, complement_mapDomain_left hZ hKL, add_zero,
    eq_comm] at h

variable (d K L) in
/-- **Block Gaussian elimination.** If `d` squares to zero, `K` and `L` are disjoint sets of
generators and the pivot block `Z` of `d` from the chains on `K` to the coefficients on `L` is
bijective, then `d` contracts onto its reduced differential on the free module on the generators
outside `K ∪ L`, by a special contraction with homotopy `z ↦ Z⁻¹ (z|_L)`. -/
noncomputable def blockEliminationContraction :
    TauCeti.LinearSpecialContraction d (blockElimination hZ) where
  incl := complement d hZ ∘ₗ lmapDomain R R (↑)
  proj := lsubtypeDomain _ ∘ₗ complement d hZ
  homotopy := blockEliminationHomotopy hZ
  dM_comp_incl := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply]
    rw [blockElimination_eq hZ hd, complement_mapDomain_subtypeDomain_complement hZ hd hKL,
      complement_d hZ hd]
  proj_comp_dM := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, lsubtypeDomain_apply]
    rw [blockElimination_eq hZ hd, complement_d hZ hd, complement_d hZ hd,
      complement_mapDomain_subtypeDomain_complement hZ hd hKL]
  proj_comp_incl := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, lmapDomain_apply, lsubtypeDomain_apply, LinearMap.id_apply,
      complement_complement hZ hd hKL]
    rw [complement_apply, homotopy_mapDomain_compl, map_zero, sub_zero, subtypeDomain_sub,
      subtypeDomain_homotopy, sub_zero, subtypeDomain_mapDomain_subtype]
  dM_comp_homotopy_add_homotopy_comp_dM := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      lmapDomain_apply, lsubtypeDomain_apply]
    rw [complement_mapDomain_subtypeDomain_complement hZ hd hKL, complement_apply]
    abel
  homotopy_comp_incl := by
    refine LinearMap.ext fun w ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, homotopy_complement hZ hKL]
  proj_comp_homotopy := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, lsubtypeDomain_apply,
      complement_homotopy hZ hKL, subtypeDomain_zero]
  homotopy_comp_homotopy := by
    refine LinearMap.ext fun z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.zero_apply, homotopy_homotopy hZ hKL]

/-- The homotopy of block Gaussian elimination is `z ↦ Z⁻¹ (z|_L)`. -/
@[simp]
theorem blockEliminationContraction_homotopy :
    (blockEliminationContraction d K L hZ hd hKL).homotopy = blockEliminationHomotopy hZ :=
  (rfl)

/-- The inclusion of block Gaussian elimination corrects a chain `w` on the remaining generators by
a chain on `K`, so that the coefficients of its boundary on `L` vanish. -/
@[simp]
theorem blockEliminationContraction_incl_apply (w : ((K ∪ L)ᶜ : Set ι) →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).incl w =
      w.mapDomain (↑) - ((blockEliminationPivotEquiv hZ).symm
        ((d (w.mapDomain (↑))).subtypeDomain (· ∈ L))).mapDomain (↑) := by
  simp only [blockEliminationContraction, LinearMap.comp_apply, lmapDomain_apply]
  rw [complement_apply, homotopy_mapDomain_compl, map_zero, sub_zero,
    blockEliminationHomotopy_apply]

/-- The projection of block Gaussian elimination removes from a chain `z` the boundary of the chain
on `K` that cancels its coefficients on `L`, and restricts to the remaining generators. -/
@[simp]
theorem blockEliminationContraction_proj_apply (z : ι →₀ R) :
    (blockEliminationContraction d K L hZ hd hKL).proj z =
      z.subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) -
        (d (((blockEliminationPivotEquiv hZ).symm
          (z.subtypeDomain (· ∈ L))).mapDomain (↑))).subtypeDomain (· ∈ ((K ∪ L)ᶜ : Set ι)) := by
  simp only [blockEliminationContraction, LinearMap.comp_apply, lsubtypeDomain_apply]
  rw [complement_apply, subtypeDomain_sub, subtypeDomain_sub, subtypeDomain_homotopy, sub_zero,
    blockEliminationHomotopy_apply]

/-- The reduced differential of block Gaussian elimination squares to zero. -/
theorem blockElimination_comp_self : blockElimination hZ ∘ₗ blockElimination hZ = 0 :=
  (blockEliminationContraction d K L hZ hd hKL).dN_comp_dN_eq_zero hd

end Contraction

/-! ### Unitriangular pivot blocks -/

section Triangular

variable {r : K → K → Prop} [IsTrans K r] [Std.Irrefl r] [Finite K] (J : K ≃ L)

omit [Finite K] in
/-- A chain on `L` is the sum of its coefficients on the generators `J k`. -/
private theorem sum_single_equiv_apply [Fintype K] (v : L →₀ R) :
    ∑ k : K, Finsupp.single (J k) (v (J k)) = v := by
  have := Fintype.ofEquiv K J
  rw [J.sum_comp (fun l ↦ Finsupp.single l (v l)), univ_sum_single]

variable (hunit : ∀ k : K, IsUnit (d (Finsupp.single (k : ι) 1) (J k)))
  (hlt : ∀ k k' : K, k ≠ k' → d (Finsupp.single (k : ι) 1) (J k') ≠ 0 → r k k')

omit [IsTrans K r] [Std.Irrefl r] [Finite K] in
/-- The coefficient of `J k'` in the image of a chain `w` under the pivot block. -/
private theorem blockEliminationPivot_apply_eq_sum [Fintype K] (w : K →₀ R) (k' : K) :
    d.blockEliminationPivot K L w (J k') = ∑ k : K, w k * d (Finsupp.single (k : ι) 1) (J k') := by
  conv_lhs => rw [← univ_sum_single w]
  simp only [map_sum, _root_.sum_apply, blockEliminationPivot_single_apply]

include hunit hlt in
/-- A unitriangular pivot block is injective: at an `r`-minimal generator of the support of a chain,
only the diagonal coefficient contributes to its image. -/
private theorem injective_blockEliminationPivot_of_isUnit_of_lt :
    Function.Injective (d.blockEliminationPivot K L) := by
  classical
  have := Fintype.ofFinite K
  have hwf : WellFounded r := Finite.wellFounded_of_trans_of_irrefl r
  refine (injective_iff_map_eq_zero _).2 fun w hw ↦ ?_
  by_contra hw0
  have hne : (w.support : Set K).Nonempty := by
    simpa [Finset.coe_nonempty, Finsupp.support_nonempty_iff] using hw0
  set k₀ := hwf.min _ hne
  have hk₀ : w k₀ ≠ 0 := Finsupp.mem_support_iff.1 (hwf.min_mem _ hne)
  have h := blockEliminationPivot_apply_eq_sum (d := d) J w k₀
  rw [hw, zero_apply, Finset.sum_eq_single k₀ (fun k _ hk ↦ ?_) (by simp)] at h
  · exact hk₀ ((hunit k₀).mul_left_eq_zero.1 h.symm)
  · by_cases hwk : w k = 0
    · rw [hwk, zero_mul]
    by_cases hc : d (Finsupp.single (k : ι) 1) (J k₀) = 0
    · rw [hc, mul_zero]
    exact absurd (hlt k k₀ hk hc) (hwf.not_lt_min _ (Finsupp.mem_support_iff.2 hwk))

include hunit hlt in
/-- A unitriangular pivot block hits every `single (J k) a`, by induction on `k` downwards from the
top of `r`: the image of `single k (a u⁻¹)`, with `u` the diagonal coefficient, is `single (J k) a`
plus terms at the generators `J k'` with `r k k'`. -/
private theorem single_mem_range_blockEliminationPivot_of_isUnit_of_lt (k : K) (a : R) :
    Finsupp.single (J k) a ∈ LinearMap.range (d.blockEliminationPivot K L) := by
  classical
  have := Fintype.ofFinite K
  have hwf : WellFounded (Function.swap r) :=
    Finite.wellFounded_of_trans_of_irrefl (Function.swap r)
  induction k using hwf.induction generalizing a with
  | _ k ih =>
    set u := d (Finsupp.single (k : ι) 1) (J k)
    have hrest : Finsupp.single (J k) a =
        d.blockEliminationPivot K L (Finsupp.single k (a * Ring.inverse u)) -
          ∑ k' ∈ Finset.univ.erase k, Finsupp.single (J k')
            (a * Ring.inverse u * d (Finsupp.single (k : ι) 1) (J k')) := by
      rw [eq_sub_iff_add_eq, ← sum_single_equiv_apply J
        (d.blockEliminationPivot K L (Finsupp.single k (a * Ring.inverse u))),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      simp only [blockEliminationPivot_single_apply]
      rw [mul_assoc, Ring.inverse_mul_cancel _ (hunit k), mul_one]
    rw [hrest]
    refine Submodule.sub_mem _ (LinearMap.mem_range_self _ _) (Submodule.sum_mem _ fun k' hk' ↦ ?_)
    by_cases hc : d (Finsupp.single (k : ι) 1) (J k') = 0
    · rw [hc, mul_zero, single_zero]
      exact Submodule.zero_mem _
    exact ih k' (hlt k k' (Finset.ne_of_mem_erase hk').symm hc) _

include hunit hlt in
/-- **A unitriangular pivot block is bijective.** Let `K` be a finite set of generators in
bijection with `L` by `J`, and `r` a strict order on `K`. If the coefficient of `J k` in `d k` is a
unit for every `k`, and the coefficient of `J k'` in `d k` vanishes for `k' ≠ k` unless `r k k'`,
then the pivot block of `d` at `(K, L)` is bijective. -/
theorem bijective_blockEliminationPivot_of_isUnit_of_lt :
    Function.Bijective (d.blockEliminationPivot K L) := by
  have := Fintype.ofFinite K
  refine ⟨injective_blockEliminationPivot_of_isUnit_of_lt J hunit hlt, fun v ↦ ?_⟩
  rw [← sum_single_equiv_apply J v]
  exact Submodule.sum_mem _ fun k _ ↦
    single_mem_range_blockEliminationPivot_of_isUnit_of_lt J hunit hlt k _

end Triangular

end LinearMap
