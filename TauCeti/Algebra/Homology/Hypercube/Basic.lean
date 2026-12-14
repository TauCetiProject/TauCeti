/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Interval
public import TauCeti.LinearAlgebra.Pi.Blocks
public import TauCeti.LinearAlgebra.Pi.Idempotent
public import TauCeti.RingTheory.Idempotents.Triangular
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-!
# Hypercubes of chain complexes

A hypercube of chain complexes, in the sense of Manolescu and Ozsváth, has a module `C S` at
every vertex `S` of the cube, the subsets `S` of a finite set `ι` of directions ordered by
inclusion, and an arrow `D_{S,T} : C S → C T` for every pair of vertices `S ⊆ T`, subject to
the relation

`∑_{S ⊆ U ⊆ T} D_{U,T} ∘ D_{S,U} = 0` for all `S ⊆ T`.

The diagonal arrows `D_{S,S}` make each vertex a chain complex; the arrows `D_{S, S ∪ {a}}`
along the edges are chain maps, up to the sign convention; the arrow along the diagonal of a
square face is a null-homotopy of the sum of the two composites of edge maps around the face; and
the arrows along higher-dimensional diagonals are the higher homotopies. These are the
surgery hypercubes of link Floer theory, whose arrows count holomorphic polygons and whose
total complexes compute the Floer homology of surgeries on links. Over a ring that is not of
characteristic two the relation fixes a sign convention: it says that the sum of all arrows
squares to zero.

## Main definitions

* `TauCeti.ChainHypercube R C`: the hypercube structures on the family `C` of `R`-modules indexed
  by `Finset ι`. The arrows are recorded for all pairs of vertices and vanish unless `S ⊆ T`, so
  that the structure is determined by its arrows (`TauCeti.ChainHypercube.ext`).
* `TauCeti.ChainHypercube.total`: the total differential on `Π S, C S`, the sum of all arrows.
* `TauCeti.ChainHypercube.ofTotal`: the hypercube whose arrows are the components of a
  square-zero endomorphism of `Π S, C S` that does not decrease the vertex.
* `TauCeti.ChainHypercube.vertexDifferential`: the direct sum of the vertex differentials.
* The negative `-H` of a hypercube `H`, with the arrows `-D_{S,T}`
  (`TauCeti.ChainHypercube.arrow_neg`).

## Main results

* `TauCeti.ChainHypercube.total_comp_total`: the total differential squares to zero, and
  `TauCeti.ChainHypercube.totalEquiv` identifies hypercubes with square-zero endomorphisms of
  `Π S, C S` that do not decrease the vertex.
* `TauCeti.ChainHypercube.sum_powerset_arrow_comp_arrow`: the relation in the form of Manolescu
  and Ozsváth, a sum over the vertices `S ∪ V` for `V ⊆ T \ S`.
* `TauCeti.ChainHypercube.arrow_comp_arrow_self`,
  `TauCeti.ChainHypercube.arrow_comp_arrow_add_arrow_comp_arrow_of_covBy`,
  `TauCeti.ChainHypercube.arrow_comp_arrow_add_arrow_comp_arrow_add_of_insert_insert`: the relation
  on the vertices, along the edges and on the square faces of the cube.
* `TauCeti.ChainHypercube.arrow_comp_arrow_comm_of_insert_insert`: in characteristic two, the edge
  maps around a square face whose corner vertices have no differential commute.
* `TauCeti.ChainHypercube.isStrictlyTriangular_total_sub_vertexDifferential`: the arrows between
  distinct vertices form an endomorphism that is strictly triangular with respect to the
  coordinate idempotents of `Π S, C S` (`LinearMap.completeOrthogonalIdempotents_single_comp_proj`).
  So for a contraction whose homotopy commutes with these idempotents, homological perturbation
  along them is a finite computation
  (`TauCeti.LinearSpecialContraction.perturbationSeries_eq_sum_of_isStrictlyTriangular`).

## References

* C. Manolescu and P. Ozsváth, *Heegaard Floer homology and integer surgeries on links*,
  arXiv:1011.1317 (hypercubes and hyperboxes of chain complexes).
-/

public section

open Finset

namespace TauCeti

variable (R : Type*) {ι : Type*} [Fintype ι] (C : Finset ι → Type*) [Semiring R]
  [∀ S, AddCommMonoid (C S)] [∀ S, Module R (C S)]

/-- A **hypercube of chain complexes** on the modules `C S` at the vertices `S ⊆ ι`: arrows
`D_{S,T} : C S → C T`, vanishing unless `S ⊆ T`, such that `∑_{S ⊆ U ⊆ T} D_{U,T} ∘ D_{S,U} = 0`
for all `S ⊆ T` (Manolescu–Ozsváth). The arrows are recorded for all pairs of vertices, so that a
hypercube is determined by its arrows. -/
@[ext]
structure ChainHypercube where
  /-- The arrow from the vertex `S` to the vertex `T`; it vanishes unless `S ⊆ T`. -/
  arrow (S T : Finset ι) : C S →ₗ[R] C T
  arrow_eq_zero ⦃S T : Finset ι⦄ : ¬S ⊆ T → arrow S T = 0
  sum_arrow_comp_arrow_of_subset ⦃S T : Finset ι⦄ : S ⊆ T → ∑ U, arrow U T ∘ₗ arrow S U = 0

namespace ChainHypercube

section Triangular

variable {R C} {C' C'' : Finset ι → Type*} [∀ S, AddCommMonoid (C' S)] [∀ S, Module R (C' S)]
  [∀ S, AddCommMonoid (C'' S)] [∀ S, Module R (C'' S)] {f : ∀ S T, C S →ₗ[R] C' T}
  {g : ∀ S T, C' S →ₗ[R] C'' T}

omit [Fintype ι] in
/-- For two families of maps between the vertices that vanish unless `S ⊆ T`, the composite
`g_{U,T} ∘ f_{S,U}` vanishes unless `U` lies between `S` and `T`. -/
theorem comp_eq_zero_of_not_subset (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0) {S U T : Finset ι} (h : ¬(S ⊆ U ∧ U ⊆ T)) :
    g U T ∘ₗ f S U = 0 := by
  rcases not_and_or.1 h with h | h <;> simp [hf h, hg h]

/-- For two families of maps between the vertices that vanish unless `S ⊆ T`, the sum
`∑_U g_{U,T} ∘ f_{S,U}` vanishes unless `S ⊆ T`. -/
theorem sum_comp_eq_zero_of_not_subset (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0) {S T : Finset ι} (h : ¬S ⊆ T) :
    ∑ U, g U T ∘ₗ f S U = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ comp_eq_zero_of_not_subset hf hg fun h' ↦ h (h'.1.trans h'.2)

/-- For two families of maps between the vertices that vanish unless `S ⊆ T`, the sum
`∑_U g_{U,S} ∘ f_{S,U}` from a vertex to itself is the single term `g_{S,S} ∘ f_{S,S}`. -/
theorem sum_comp_self (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0) (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0)
    (S : Finset ι) : ∑ U, g U S ∘ₗ f S U = g S S ∘ₗ f S S :=
  Fintype.sum_eq_single S fun _ hU ↦
    comp_eq_zero_of_not_subset hf hg fun h ↦ hU (h.2.antisymm h.1)

/-- For two families of maps between the vertices that vanish unless `S ⊆ T`, if `f_{S,U}`
vanishes for every `S ⊆ U ⊂ T`, the sum `∑_U g_{U,T} ∘ f_{S,U}` is the single term
`g_{T,T} ∘ f_{S,T}`. -/
theorem sum_comp_eq_self_comp (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0) {S T : Finset ι}
    (h : ∀ ⦃U⦄, S ⊆ U → U ⊂ T → f S U = 0) : ∑ U, g U T ∘ₗ f S U = g T T ∘ₗ f S T :=
  Fintype.sum_eq_single T fun U hU ↦ by
    by_cases hUT : U ⊆ T
    · by_cases hSU : S ⊆ U
      · rw [h hSU (hUT.ssubset_of_ne hU), LinearMap.comp_zero]
      · exact comp_eq_zero_of_not_subset hf hg fun h' ↦ hSU h'.1
    · exact comp_eq_zero_of_not_subset hf hg fun h' ↦ hUT h'.2

/-- For two families of maps between the vertices that vanish unless `S ⊆ T`, if `g_{U,T}`
vanishes for every `S ⊂ U ⊆ T`, the sum `∑_U g_{U,T} ∘ f_{S,U}` is the single term
`g_{S,T} ∘ f_{S,S}`. -/
theorem sum_comp_eq_comp_self (hf : ∀ ⦃S T⦄, ¬S ⊆ T → f S T = 0)
    (hg : ∀ ⦃S T⦄, ¬S ⊆ T → g S T = 0) {S T : Finset ι}
    (h : ∀ ⦃U⦄, S ⊂ U → U ⊆ T → g U T = 0) : ∑ U, g U T ∘ₗ f S U = g S T ∘ₗ f S S :=
  Fintype.sum_eq_single S fun U hU ↦ by
    by_cases hSU : S ⊆ U
    · by_cases hUT : U ⊆ T
      · rw [h (hSU.ssubset_of_ne (Ne.symm hU)) hUT, LinearMap.zero_comp]
      · exact comp_eq_zero_of_not_subset hf hg fun h' ↦ hUT h'.2
    · exact comp_eq_zero_of_not_subset hf hg fun h' ↦ hSU h'.1

end Triangular

variable {R C} (H : ChainHypercube R C)

/-- A composite of two arrows vanishes unless it passes through a vertex between its ends. -/
theorem arrow_comp_arrow_eq_zero {S U T : Finset ι} (h : ¬(S ⊆ U ∧ U ⊆ T)) :
    H.arrow U T ∘ₗ H.arrow S U = 0 :=
  comp_eq_zero_of_not_subset H.arrow_eq_zero H.arrow_eq_zero h

/-- **The hypercube relation**: `∑_U D_{U,T} ∘ D_{S,U} = 0` for all vertices `S` and `T`. -/
theorem sum_arrow_comp_arrow (S T : Finset ι) : ∑ U, H.arrow U T ∘ₗ H.arrow S U = 0 := by
  by_cases hST : S ⊆ T
  · exact H.sum_arrow_comp_arrow_of_subset hST
  · exact sum_comp_eq_zero_of_not_subset H.arrow_eq_zero H.arrow_eq_zero hST

/-- The hypercube relation as a sum over the vertices between `S` and `T`. -/
theorem sum_Icc_arrow_comp_arrow [DecidableEq ι] (S T : Finset ι) :
    ∑ U ∈ Icc S T, H.arrow U T ∘ₗ H.arrow S U = 0 := by
  rw [← H.sum_arrow_comp_arrow S T]
  exact sum_subset (subset_univ _) fun U _ hU ↦
    H.arrow_comp_arrow_eq_zero (by simpa using hU)

/-- **The hypercube relation in the form of Manolescu and Ozsváth**: for `S ⊆ T`, the sum over
the vertices `S ∪ V` with `V ⊆ T \ S` of `D_{S ∪ V, T} ∘ D_{S, S ∪ V}` vanishes. -/
theorem sum_powerset_arrow_comp_arrow [DecidableEq ι] {S T : Finset ι} (hST : S ⊆ T) :
    ∑ V ∈ (T \ S).powerset, H.arrow (S ∪ V) T ∘ₗ H.arrow S (S ∪ V) = 0 := by
  rw [← H.sum_Icc_arrow_comp_arrow S T, Icc_eq_image_powerset hST, sum_image]
  intro V hV W hW hVW
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at hV hW hVW
  rw [← union_sdiff_cancel_left (disjoint_sdiff.mono_right hV), hVW,
    union_sdiff_cancel_left (disjoint_sdiff.mono_right hW)]

/-- **Vertices are chain complexes**: the diagonal arrow `D_{S,S}` squares to zero. -/
@[simp]
theorem arrow_comp_arrow_self (S : Finset ι) : H.arrow S S ∘ₗ H.arrow S S = 0 := by
  rw [← H.sum_arrow_comp_arrow S S, sum_comp_self H.arrow_eq_zero H.arrow_eq_zero]

/-- Elementwise form of `ChainHypercube.arrow_comp_arrow_self`: `D_{S,S} (D_{S,S} x) = 0`. -/
@[simp]
theorem arrow_comp_arrow_self_apply (S : Finset ι) (x : C S) : H.arrow S S (H.arrow S S x) = 0 :=
  LinearMap.congr_fun (H.arrow_comp_arrow_self S) x

/-- **Edges are chain maps**: along an edge `S ⋖ T` of the cube, that is `T = S ∪ {a}` for some
`a ∉ S`, the edge arrow `D_{S,T}` anticommutes with the vertex differentials,
`D_{T,T} ∘ D_{S,T} + D_{S,T} ∘ D_{S,S} = 0`. -/
theorem arrow_comp_arrow_add_arrow_comp_arrow_of_covBy {S T : Finset ι} (hST : S ⋖ T) :
    H.arrow T T ∘ₗ H.arrow S T + H.arrow S T ∘ₗ H.arrow S S = 0 := by
  rw [← H.sum_arrow_comp_arrow S T, Fintype.sum_eq_add T S hST.ne']
  rintro U ⟨hUT, hUS⟩
  refine H.arrow_comp_arrow_eq_zero fun h ↦ ?_
  rcases hST.wcovBy.eq_or_eq h.1 h.2 with rfl | rfl <;> simp_all

/-- **The relation on a square face**: from `S` to `T = S ∪ {a, b}`, for distinct `a, b ∉ S`, the
two composites of edge arrows around the square, `D_{S ∪ {a},T} ∘ D_{S,S ∪ {a}}` and
`D_{S ∪ {b},T} ∘ D_{S,S ∪ {b}}`, sum to minus the terms `D_{T,T} ∘ D_{S,T} + D_{S,T} ∘ D_{S,S}`, so
the diagonal arrow `D_{S,T}` is a null-homotopy of the sum of the two composites. -/
theorem arrow_comp_arrow_add_arrow_comp_arrow_add_of_insert_insert [DecidableEq ι] {S : Finset ι}
    {a b : ι} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    H.arrow (insert a S) (insert a (insert b S)) ∘ₗ H.arrow S (insert a S) +
        H.arrow (insert b S) (insert a (insert b S)) ∘ₗ H.arrow S (insert b S) +
      (H.arrow (insert a (insert b S)) (insert a (insert b S)) ∘ₗ
          H.arrow S (insert a (insert b S)) +
        H.arrow S (insert a (insert b S)) ∘ₗ H.arrow S S) = 0 := by
  -- The vertices `S ∪ V` for `V ⊆ {a, b}` are `S`, `S ∪ {b}`, `S ∪ {a}` and `S ∪ {a, b}`.
  have hV (F : Finset ι → (C S →ₗ[R] C (insert a (insert b S)))) :
      ∑ V ∈ (insert a (insert b S) \ S).powerset, F (S ∪ V) =
        F S + F (insert b S) + (F (insert a S) + F (insert a (insert b S))) := by
    simp only [insert_sdiff_of_notMem _ ha, insert_sdiff_of_notMem _ hb, Finset.sdiff_self,
      sum_powerset_insert, mem_insert, hab, notMem_empty, or_false, not_false_eq_true,
      powerset_empty, sum_singleton, Finset.union_empty, Finset.union_insert]
  rw [← (hV fun U ↦ H.arrow U _ ∘ₗ H.arrow S U).symm.trans
    (H.sum_powerset_arrow_comp_arrow ((subset_insert _ _).trans (subset_insert _ _)))]
  ac_rfl

/-- **Edge maps around a square anticommute when the corner vertices have no differential**: from
`S` to `T = S ∪ {a, b}`, for distinct `a, b ∉ S`, if `D_{S,S} = 0` and `D_{T,T} = 0` then the two
composites of edge arrows around the square sum to zero. -/
theorem arrow_comp_arrow_add_arrow_comp_arrow_of_insert_insert [DecidableEq ι] {S : Finset ι}
    {a b : ι} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) (hS : H.arrow S S = 0)
    (hT : H.arrow (insert a (insert b S)) (insert a (insert b S)) = 0) :
    H.arrow (insert a S) (insert a (insert b S)) ∘ₗ H.arrow S (insert a S) +
      H.arrow (insert b S) (insert a (insert b S)) ∘ₗ H.arrow S (insert b S) = 0 := by
  simpa [hS, hT] using H.arrow_comp_arrow_add_arrow_comp_arrow_add_of_insert_insert ha hb hab

/-- **Edge maps around a square commute in characteristic two when the corner vertices have no
differential**: over a ring with `2 = 0`, from `S` to `T = S ∪ {a, b}`, for distinct `a, b ∉ S`, if
`D_{S,S} = 0` and `D_{T,T} = 0` then the two composites of edge arrows around the square agree. -/
theorem arrow_comp_arrow_comm_of_insert_insert [DecidableEq ι] (h2 : (2 : R) = 0) {S : Finset ι}
    {a b : ι} (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) (hS : H.arrow S S = 0)
    (hT : H.arrow (insert a (insert b S)) (insert a (insert b S)) = 0) :
    H.arrow (insert a S) (insert a (insert b S)) ∘ₗ H.arrow S (insert a S) =
      H.arrow (insert b S) (insert a (insert b S)) ∘ₗ H.arrow S (insert b S) := by
  ext x
  set y := (H.arrow (insert b S) (insert a (insert b S)) ∘ₗ H.arrow S (insert b S)) x
  have hy : y + y = 0 := by rw [← two_smul R, h2, zero_smul]
  have hx := LinearMap.congr_fun (H.arrow_comp_arrow_add_arrow_comp_arrow_of_insert_insert ha hb
    hab hS hT) x
  rw [LinearMap.add_apply, LinearMap.zero_apply] at hx
  -- `y` is its own additive inverse, and additive inverses in a monoid are unique.
  exact left_neg_eq_right_neg hx hy

/-! ### The total complex -/

/-- The **total differential** of a hypercube: the endomorphism of `Π S, C S` whose component from
`S` to `T` is the arrow `D_{S,T}`, assembled from the arrows by `LinearMap.ofBlocks`. -/
def total : Module.End R ((S : Finset ι) → C S) :=
  LinearMap.ofBlocks H.arrow

/-- The total differential is the endomorphism assembled from the arrows by
`LinearMap.ofBlocks`. -/
theorem total_def : H.total = LinearMap.ofBlocks H.arrow :=
  (rfl)

@[simp]
theorem total_apply (x : (S : Finset ι) → C S) (T : Finset ι) :
    H.total x T = ∑ S, H.arrow S T (x S) :=
  LinearMap.ofBlocks_apply _ _ _

/-- The component of the total differential from `S` to `T` is the arrow `D_{S,T}`. -/
@[simp]
theorem proj_comp_total_comp_single [DecidableEq ι] (S T : Finset ι) :
    LinearMap.proj T ∘ₗ H.total ∘ₗ LinearMap.single R C S = H.arrow S T :=
  LinearMap.proj_comp_ofBlocks_comp_single _ _ _

/-- A hypercube is determined by its total differential. -/
theorem total_injective : Function.Injective (total : ChainHypercube R C → _) :=
  fun _ _ h ↦ ChainHypercube.ext (LinearMap.ofBlocks_injective h)

/-- **The total differential squares to zero**, so `Π S, C S` with the total differential is a
chain complex, the total complex of the hypercube. -/
@[simp]
theorem total_comp_total : H.total ∘ₗ H.total = 0 := by
  rw [total_def, LinearMap.ofBlocks_comp_ofBlocks, ← LinearMap.ofBlocks_zero]
  exact congrArg LinearMap.ofBlocks (funext₂ H.sum_arrow_comp_arrow)

/-- Elementwise form of `ChainHypercube.total_comp_total`: `D (D x) = 0`. -/
@[simp]
theorem total_comp_total_apply (x : (S : Finset ι) → C S) : H.total (H.total x) = 0 :=
  LinearMap.congr_fun H.total_comp_total x

section OfTotal

variable [DecidableEq ι]

/-- The hypercube whose arrows are the components of a square-zero endomorphism `δ` of
`Π S, C S` whose component from `S` to `T` vanishes unless `S ⊆ T`. -/
def ofTotal (δ : Module.End R ((S : Finset ι) → C S))
    (hδ : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S = 0)
    (hδδ : δ ∘ₗ δ = 0) : ChainHypercube R C where
  arrow S T := LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S
  arrow_eq_zero := hδ
  sum_arrow_comp_arrow_of_subset S T _ := by
    simpa [hδδ] using (LinearMap.proj_comp_comp_comp_single_eq_sum R C δ δ S T).symm

variable (δ : Module.End R ((S : Finset ι) → C S))
  (hδ : ∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S = 0)
  (hδδ : δ ∘ₗ δ = 0)

@[simp]
theorem arrow_ofTotal (S T : Finset ι) :
    (ofTotal δ hδ hδδ).arrow S T = LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S :=
  (rfl)

@[simp]
theorem total_ofTotal : (ofTotal δ hδ hδδ).total = δ :=
  LinearMap.ofBlocks_proj_comp_comp_single δ

end OfTotal

@[simp]
theorem ofTotal_total [DecidableEq ι] :
    ofTotal H.total (fun S T h ↦ by simp [H.arrow_eq_zero h]) H.total_comp_total = H := by
  ext S T : 3
  simp

/-- **Hypercubes are square-zero endomorphisms that do not decrease the vertex**: a hypercube
structure on `C` is the same as a square-zero endomorphism of `Π S, C S` whose component from `S`
to `T` vanishes unless `S ⊆ T`, through the total differential. -/
def totalEquiv [DecidableEq ι] : ChainHypercube R C ≃
    {δ : Module.End R ((S : Finset ι) → C S) //
      (∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S = 0) ∧
        δ ∘ₗ δ = 0} where
  toFun H := ⟨H.total, fun S T h ↦ by simp [H.arrow_eq_zero h], H.total_comp_total⟩
  invFun δ := ofTotal δ.val δ.property.1 δ.property.2
  left_inv H := H.ofTotal_total
  right_inv δ := Subtype.ext (total_ofTotal _ _ _)

@[simp]
theorem totalEquiv_apply_coe [DecidableEq ι] : (totalEquiv H : Module.End R _) = H.total :=
  (rfl)

@[simp]
theorem totalEquiv_symm_apply [DecidableEq ι]
    (δ : {δ : Module.End R ((S : Finset ι) → C S) //
      (∀ ⦃S T : Finset ι⦄, ¬S ⊆ T → LinearMap.proj T ∘ₗ δ ∘ₗ LinearMap.single R C S = 0) ∧
        δ ∘ₗ δ = 0}) :
    totalEquiv.symm δ = ofTotal δ.val δ.property.1 δ.property.2 :=
  (rfl)

/-! ### The vertex differentials and the arrows between distinct vertices -/

/-- The direct sum of the **vertex differentials** `D_{S,S}`, the diagonal part of the total
differential. -/
def vertexDifferential : Module.End R ((S : Finset ι) → C S) :=
  LinearMap.piMap fun S ↦ H.arrow S S

/-- The vertex differential is the coordinatewise map of the diagonal arrows. -/
theorem vertexDifferential_def : H.vertexDifferential = LinearMap.piMap fun S ↦ H.arrow S S :=
  (rfl)

@[simp]
theorem vertexDifferential_apply (x : (S : Finset ι) → C S) (S : Finset ι) :
    H.vertexDifferential x S = H.arrow S S (x S) := by
  simp [vertexDifferential]

/-- The diagonal component of the vertex differential at `S` is the arrow `D_{S,S}`. -/
@[simp]
theorem proj_comp_vertexDifferential_comp_single_self [DecidableEq ι] (S : Finset ι) :
    LinearMap.proj S ∘ₗ H.vertexDifferential ∘ₗ LinearMap.single R C S = H.arrow S S := by
  ext x
  simp

/-- The vertex differential has no component between distinct vertices. -/
theorem proj_comp_vertexDifferential_comp_single_of_ne [DecidableEq ι] {S T : Finset ι}
    (h : S ≠ T) :
    LinearMap.proj T ∘ₗ H.vertexDifferential ∘ₗ LinearMap.single R C S = 0 := by
  ext x
  simp [Pi.single_eq_of_ne' h]

@[simp]
theorem vertexDifferential_comp_vertexDifferential :
    H.vertexDifferential ∘ₗ H.vertexDifferential = 0 := by
  ext x S
  exact congr($(H.arrow_comp_arrow_self S) (x S))

/-- Elementwise form of `ChainHypercube.vertexDifferential_comp_vertexDifferential`. -/
@[simp]
theorem vertexDifferential_comp_vertexDifferential_apply (x : (S : Finset ι) → C S) :
    H.vertexDifferential (H.vertexDifferential x) = 0 :=
  LinearMap.congr_fun H.vertexDifferential_comp_vertexDifferential x

/-- The vertex differential is diagonal: it commutes with the coordinate idempotents. -/
theorem commute_single_comp_proj_vertexDifferential [DecidableEq ι] (S : Finset ι) :
    Commute (LinearMap.single R C S ∘ₗ LinearMap.proj S) H.vertexDifferential := by
  ext T x U
  by_cases h : U = S
  · subst h
    by_cases hT : T = U
    · subst hT
      simp
    · simp [Pi.single_eq_of_ne' hT]
  · simp [Pi.single_eq_of_ne h]

/-- **The arrows between distinct vertices are strictly triangular**: the total differential
minus the vertex differentials only has components from `S` to `T` for `S ⊂ T`, with respect to
the coordinate idempotents of `Π S, C S`. -/
theorem isStrictlyTriangular_total_sub_vertexDifferential {R : Type*} [Semiring R]
    [DecidableEq ι] {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
    (H : ChainHypercube R C) :
    IsStrictlyTriangular (fun S ↦ LinearMap.single R C S ∘ₗ LinearMap.proj S)
      (H.total - H.vertexDifferential) := by
  refine isStrictlyTriangular_iff.2 fun S T hST ↦ ?_
  rw [LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff, LinearMap.sub_comp,
    LinearMap.comp_sub, proj_comp_total_comp_single, sub_eq_zero]
  by_cases h : S = T
  · subst h
    exact (H.proj_comp_vertexDifferential_comp_single_self S).symm
  · rw [H.arrow_eq_zero fun h' ↦ hST (lt_of_le_of_ne h' h),
      H.proj_comp_vertexDifferential_comp_single_of_ne h]

/-- The component from `S` to `T` of the arrows between distinct vertices vanishes unless
`S ⊂ T`. -/
theorem proj_comp_total_sub_vertexDifferential_comp_single_of_not_ssubset {R : Type*} [Semiring R]
    [DecidableEq ι] {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
    (H : ChainHypercube R C) {S T : Finset ι} (h : ¬S ⊂ T) :
    LinearMap.proj T ∘ₗ (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S = 0 :=
  (LinearMap.single_comp_proj_mul_mul_single_comp_proj_eq_zero_iff R C _ S T).1
    (H.isStrictlyTriangular_total_sub_vertexDifferential.mul_mul_eq_zero h)

/-- Between distinct vertices, the component of the arrows between distinct vertices is the arrow
of `H`. -/
theorem proj_comp_total_sub_vertexDifferential_comp_single_of_ne {R : Type*} [Semiring R]
    [DecidableEq ι] {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)] [∀ S, Module R (C S)]
    (H : ChainHypercube R C) {S T : Finset ι} (h : S ≠ T) :
    LinearMap.proj T ∘ₗ (H.total - H.vertexDifferential) ∘ₗ LinearMap.single R C S =
      H.arrow S T := by
  rw [LinearMap.sub_comp, LinearMap.comp_sub, proj_comp_total_comp_single,
    H.proj_comp_vertexDifferential_comp_single_of_ne h, sub_zero]

end ChainHypercube

end TauCeti

/-! ### The negative of a hypercube -/

namespace TauCeti.ChainHypercube

variable {R ι : Type*} [Semiring R] [Fintype ι] {C : Finset ι → Type*} [∀ S, AddCommGroup (C S)]
  [∀ S, Module R (C S)]

/-- The **negative** of a hypercube has the arrows `-D_{S,T}`. The hypercube relation is
quadratic in the arrows, so they satisfy it again. Its vertex complexes are those of the
hypercube with the differentials negated. -/
instance : Neg (ChainHypercube R C) where
  neg H :=
    { arrow S T := -H.arrow S T
      arrow_eq_zero S T h := by rw [H.arrow_eq_zero h, neg_zero]
      sum_arrow_comp_arrow_of_subset S T h := by
        simpa only [LinearMap.neg_comp, LinearMap.comp_neg, neg_neg] using
          H.sum_arrow_comp_arrow_of_subset h }

@[simp]
theorem arrow_neg (H : ChainHypercube R C) (S T : Finset ι) : (-H).arrow S T = -H.arrow S T :=
  (rfl)

/-- The total differential of the negative of a hypercube is the negative of its total
differential. -/
@[simp]
theorem total_neg (H : ChainHypercube R C) : (-H).total = -H.total := by
  ext x T
  simp [Finset.sum_neg_distrib]

instance : InvolutiveNeg (ChainHypercube R C) where
  neg_neg H := ChainHypercube.ext <| funext₂ fun S T ↦ by simp

end TauCeti.ChainHypercube
