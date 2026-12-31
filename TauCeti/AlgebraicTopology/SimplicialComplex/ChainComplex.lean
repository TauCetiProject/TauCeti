/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Single
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Finiteness.Finsupp
public import TauCeti.Algebra.BigOperators.AlternatingSum
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cell

/-!
# The ordered simplicial chain complex

For a simplicial complex with linearly ordered vertices, its simplicial chains are the free
modules on the faces of each dimension.  The boundary of a face with increasing vertex list
`[v₀, ..., vₙ]` is the alternating sum of the faces obtained by deleting one vertex:

`∂[v₀, ..., vₙ] = ∑ j, (-1) ^ j [v₀, ..., v̂ⱼ, ..., vₙ]`.

This file packages the alternating boundary as a chain complex over any coefficient ring.  The
signs are central, so the coefficient ring need not be commutative.

The comparison with the cellular chain complex of the realization is separate.  Both complexes
are indexed by `RealizationCell`, so that comparison reduces to computing the cellular incidence
coefficients in these ordered coordinates.  Over a nontrivial coefficient ring, the support of each
simplicial cell boundary is the set of its codimension-one faces
(`TauCeti.OrderedSimplicialChain.support_boundaryCell`).  Over any coefficient ring, the boundary of
a multiple of a positive-dimensional cell vanishes only when the coefficient does
(`TauCeti.OrderedSimplicialChain.boundary_single_eq_zero_iff`).

On a finite vertex type the chain modules are finitely generated. Over a ring with the strong
rank condition, the rank of the `n`-chains is the number of faces with `n + 1` vertices
(`TauCeti.finrank_orderedSimplicialChainComplex_X`).

## Main definitions

* `TauCeti.OrderedSimplicialChain`: finite linear combinations of ordered simplicial cells.
* `TauCeti.OrderedSimplicialChain.boundary`: the alternating simplicial boundary.
* `TauCeti.orderedSimplicialChainComplex`: the resulting chain complex of modules.
* `TauCeti.orderedSimplicialChainComplexXHomOfLinearMap`: the morphism between objects of ordered
  chain complexes given by a linear map of chains.
* `TauCeti.orderedSimplicialChainComplexHomOfLinear`: the morphism of ordered chain complexes
  given by linear maps of chains commuting with the boundary.
* `TauCeti.orderedSimplicialChainComplexAugmentation`: the augmentation of the ordered chain
  complex, a chain map to the coefficient ring in degree `0`.

## References

* A. Hatcher, *Algebraic Topology*, Section 2.1.
-/

public section

noncomputable section

open CategoryTheory Finsupp

universe u v

namespace TauCeti

variable {ι : Type u} [LinearOrder ι]
variable (K : _root_.AbstractSimplicialComplex ι)

/-- Ordered simplicial `n`-chains with coefficients in `R`: finite linear combinations of the
`n`-dimensional faces, oriented by their increasing vertex enumerations. -/
abbrev OrderedSimplicialChain (R : Type v) [Semiring R] (n : ℕ) :=
  _root_.AbstractSimplicialComplex.RealizationCell K n →₀ R

namespace OrderedSimplicialChain

variable {K}

omit [LinearOrder ι] in
/-- A chain all of whose cells are spanned by vertices of one cell `c` of the same dimension is a
multiple of `c`. -/
theorem eq_single_of_forall_mem_support_subset {R : Type v} [Semiring R] {n : ℕ}
    {x : OrderedSimplicialChain K R n} {c : _root_.AbstractSimplicialComplex.RealizationCell K n}
    (hx : ∀ d ∈ x.support, d.val.val ⊆ c.val.val) : x = single c (x c) :=
  Finsupp.support_subset_singleton.mp fun d hd ↦ Finset.mem_singleton.mpr
    (_root_.AbstractSimplicialComplex.RealizationCell.ext
      (Finset.eq_of_subset_of_card_le (hx d hd) (by rw [c.property, d.property])))

variable (R : Type v) [Ring R]

/-- The boundary of a single `(n + 1)`-dimensional simplicial cell is the alternating sum of its
deleted-vertex faces. -/
def boundaryCell {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) :
    OrderedSimplicialChain K R n :=
  ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (c.face j) 1

/-- The coefficient of a codimension-one face in the boundary of a cell is its alternating
sign. -/
@[simp]
theorem boundaryCell_apply_face {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) (j : Fin (n + 2)) :
    boundaryCell R c (c.face j) = (-1 : R) ^ (j : ℕ) := by
  classical
  rw [boundaryCell, sum_apply, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have hface : c.face i ≠ c.face j := fun h => hij (c.face_injective h)
    simp [hface]
  · simp

/-- A cell which is not a codimension-one subface has coefficient zero in the boundary. -/
theorem boundaryCell_apply_eq_zero_of_not_subset {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1))
    (d : _root_.AbstractSimplicialComplex.RealizationCell K n)
    (h : ¬ d.val.val ⊆ c.val.val) : boundaryCell R c d = 0 := by
  classical
  rw [boundaryCell, sum_apply]
  apply Finset.sum_eq_zero
  intro j _
  have hface : c.face j ≠ d := by
    intro hj
    apply h
    rw [← hj]
    simpa only [_root_.AbstractSimplicialComplex.RealizationCell.face_val] using
      Finset.erase_subset (c.vertexEmbedding j) c.val.val
  simp [hface]

/-- Over a nontrivial ring, a cell has nonzero boundary coefficient exactly when it is a
codimension-one subface. -/
@[simp]
theorem boundaryCell_apply_ne_zero_iff [Nontrivial R] {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1))
    (d : _root_.AbstractSimplicialComplex.RealizationCell K n) :
    boundaryCell R c d ≠ 0 ↔ d.val.val ⊆ c.val.val := by
  constructor
  · intro hne
    by_contra hdc
    exact hne (boundaryCell_apply_eq_zero_of_not_subset R c d hdc)
  · intro hdc
    obtain ⟨j, rfl⟩ := (c.exists_face_eq_iff_subset d).mpr hdc
    rw [boundaryCell_apply_face]
    exact (isUnit_neg_one.pow (j : ℕ)).ne_zero

/-- Over a nontrivial ring, the support of a cell boundary is precisely the set of its
codimension-one faces. -/
theorem support_boundaryCell [Nontrivial R] {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) :
    (boundaryCell R c).support = Finset.univ.image c.face := by
  classical
  ext d
  rw [Finsupp.mem_support_iff, boundaryCell_apply_ne_zero_iff, Finset.mem_image]
  simp only [Finset.mem_univ, true_and]
  exact (c.exists_face_eq_iff_subset d).symm

/-- The explicit alternating-sum formula for the boundary of one cell. -/
theorem boundaryCell_def {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) :
    boundaryCell R c = ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (c.face j) 1 :=
  (rfl)

/-- The ordered simplicial boundary, extended linearly from cells. -/
def boundary (n : ℕ) : OrderedSimplicialChain K R (n + 1) →ₗ[R] OrderedSimplicialChain K R n :=
  linearCombination R (boundaryCell R)

/-- The boundary of a cell with coefficient one is its alternating deleted-face sum. -/
theorem boundary_single_one {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) :
    boundary R n (single c 1) = boundaryCell R c := by
  rw [boundary, linearCombination_single, one_smul]

/-- The boundary of a scalar multiple of a cell is the corresponding alternating sum with that
coefficient on every face. -/
@[simp]
theorem boundary_single {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) (a : R) :
    boundary R n (single c a) =
      ∑ j : Fin (n + 2), (-1 : R) ^ (j : ℕ) • single (c.face j) a := by
  have hc : ∀ j : ℕ, a * (-1 : R) ^ j = (-1) ^ j * a := fun j ↦
    ((Commute.neg_one_right a).pow_right j).eq
  simp only [boundary, linearCombination_single, boundaryCell, Finset.smul_sum, smul_single,
    smul_eq_mul, mul_one, hc]

/-- The boundary of an ordered edge is its terminal vertex minus its initial vertex. -/
theorem boundary_single_edge (c : _root_.AbstractSimplicialComplex.RealizationCell K 1) (a : R) :
    boundary R 0 (single c a) =
      single (_root_.AbstractSimplicialComplex.RealizationCell.vertex K (c.vertexEmbedding 1)) a -
        single
          (_root_.AbstractSimplicialComplex.RealizationCell.vertex K (c.vertexEmbedding 0)) a := by
  have h₀ : c.face 0 =
      _root_.AbstractSimplicialComplex.RealizationCell.vertex K (c.vertexEmbedding 1) := by
    rw [(c.face 0).eq_vertex]
    congr 1
    simp
  have h₁ : c.face 1 =
      _root_.AbstractSimplicialComplex.RealizationCell.vertex K (c.vertexEmbedding 0) := by
    rw [(c.face 1).eq_vertex]
    congr 1
    simp
  rw [boundary_single, Fin.sum_univ_two, h₀, h₁]
  simp [sub_eq_add_neg]

/-- The boundary of an edge with named ordered vertices `a < b` is `[b] - [a]`. -/
theorem boundary_single_of_val_eq_pair
    (c : _root_.AbstractSimplicialComplex.RealizationCell K 1) {a b : ι}
    (hab : a < b) (hc : c.val.val = {a, b}) (r : R) :
    boundary R 0 (single c r) =
      single (_root_.AbstractSimplicialComplex.RealizationCell.vertex K b) r -
        single (_root_.AbstractSimplicialComplex.RealizationCell.vertex K a) r := by
  obtain ⟨h0, h1⟩ := c.vertexEmbedding_of_val_eq_pair hab hc
  rw [boundary_single_edge, h0, h1]

/-- The boundary of an ordered triangle is its three ordered edges with alternating signs. -/
theorem boundary_single_triangle
    (c : _root_.AbstractSimplicialComplex.RealizationCell K 2) (a : R) :
    boundary R 1 (single c a) =
      single (c.face 0) a - single (c.face 1) a + single (c.face 2) a := by
  rw [boundary_single, Fin.sum_univ_three]
  simp [sub_eq_add_neg]

/-- The boundary of a triangle with named ordered vertices `a < b < d` is
`[b,d] - [a,d] + [a,b]`, for any cells carrying those three edge vertex sets. -/
theorem boundary_single_of_val_eq_triple
    (c : _root_.AbstractSimplicialComplex.RealizationCell K 2)
    (eab ead ebd : _root_.AbstractSimplicialComplex.RealizationCell K 1) {a b d : ι}
    (hab : a < b) (hbd : b < d) (hc : c.val.val = {a, b, d})
    (heab : eab.val.val = {a, b}) (head : ead.val.val = {a, d})
    (hebd : ebd.val.val = {b, d}) (r : R) :
    boundary R 1 (single c r) = single ebd r - single ead r + single eab r := by
  obtain ⟨hbd', had', hab'⟩ := c.face_val_of_val_eq_triple hab hbd hc
  have hf0 : c.face 0 = ebd :=
    _root_.AbstractSimplicialComplex.RealizationCell.ext (hbd'.trans hebd.symm)
  have hf1 : c.face 1 = ead :=
    _root_.AbstractSimplicialComplex.RealizationCell.ext (had'.trans head.symm)
  have hf2 : c.face 2 = eab :=
    _root_.AbstractSimplicialComplex.RealizationCell.ext (hab'.trans heab.symm)
  rw [boundary_single_triangle, hf0, hf1, hf2]

/-- The boundary of a multiple of a positive-dimensional cell vanishes only when the coefficient
does: the face opposite the first vertex carries that coefficient. -/
theorem boundary_single_eq_zero_iff {n : ℕ}
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) (a : R) :
    boundary R n (single c a) = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, single_zero, map_zero]⟩
  have h0 := congrArg (fun z ↦ z (c.face 0)) h
  simpa only [boundary_single, sum_apply, smul_apply, single_apply,
    c.face_injective.eq_iff, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    Fin.val_zero, pow_zero, one_smul, FunLike.coe_zero, Pi.zero_apply] using h0

variable {R} in
/-- Every cell in the support of the image, under a linear map, of the boundary of a cell lies in
the support of the image of one of its codimension-one faces. -/
theorem exists_mem_support_face_of_mem_support_boundary {κ : Type*} {n : ℕ}
    (f : OrderedSimplicialChain K R n →ₗ[R] κ →₀ R)
    (c : _root_.AbstractSimplicialComplex.RealizationCell K (n + 1)) {e : κ}
    (he : e ∈ (f (boundary R n (single c 1))).support) :
    ∃ j, e ∈ (f (single (c.face j) 1)).support := by
  classical
  rw [boundary_single, map_sum] at he
  obtain ⟨j, -, he⟩ := Finsupp.mem_support_finsetSum _ he
  rw [map_smul] at he
  exact ⟨j, Finsupp.support_smul he⟩

/-- The boundary of a boundary vanishes. -/
theorem boundary_boundary (n : ℕ) :
    boundary (K := K) R n ∘ₗ boundary (K := K) R (n + 1) = 0 := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, LinearMap.zero_apply,
    boundary_single, map_sum, map_smul, Finset.smul_sum]
  have h := sum_neg_one_pow_smul_sum_neg_one_pow_smul_eq_zero
      (fun i j ↦ single ((c.face i).face j) (1 : R)) fun i j hij ↦ by
        exact congrArg (fun d ↦ single d (1 : R))
          (by simpa [Fin.succAbove_castSucc_of_le i j hij,
              Fin.predAbove_castSucc_of_le j i hij] using
            (_root_.AbstractSimplicialComplex.RealizationCell.face_face c i.castSucc j).symm)
  simp_rw [← Int.cast_smul_eq_zsmul R] at h
  simpa only [Int.cast_pow, Int.cast_neg, Int.cast_one, Finset.smul_sum] using h

/-- The coefficients of the boundary of a `1`-chain sum to zero. -/
theorem augmentation_comp_boundary :
    linearCombination R (fun _ : _root_.AbstractSimplicialComplex.RealizationCell K 0 ↦ (1 : R)) ∘ₗ
      boundary R 0 = 0 := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp [Fin.sum_univ_two]

end OrderedSimplicialChain

/-- The ordered simplicial chain complex of `K`, with one basis vector for every face and the
usual alternating deleted-vertex boundary. -/
def orderedSimplicialChainComplex (R : Type v) [Ring R] :
    ChainComplex (ModuleCat.{max u v} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (OrderedSimplicialChain K R n))
    (fun n ↦ ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R n)) fun n ↦ by
      rw [← ModuleCat.ofHom_comp, OrderedSimplicialChain.boundary_boundary (K := K)]
      rfl

variable {K}
variable (R : Type v) [Ring R]

/-- The object in degree `n` of the ordered simplicial chain complex is the free module on the
`n`-dimensional faces. -/
@[simp]
theorem orderedSimplicialChainComplex_X (n : ℕ) :
    (orderedSimplicialChainComplex K R).X n = ModuleCat.of R (OrderedSimplicialChain K R n) :=
  (rfl)

/-- After identifying the objects with the free modules on cells, the differential of the
ordered simplicial chain complex is the alternating simplicial boundary. -/
@[simp]
theorem orderedSimplicialChainComplex_d (n : ℕ) :
    (orderedSimplicialChainComplex K R).d (n + 1) n =
      eqToHom (orderedSimplicialChainComplex_X R (n + 1)) ≫
        ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R n) ≫
          eqToHom (orderedSimplicialChainComplex_X R n).symm := by
  simp only [orderedSimplicialChainComplex, ChainComplex.of_d]
  rfl

/-- The canonical linear equivalence from the object of the ordered simplicial chain complex in
degree `n` to the concrete free module of ordered `n`-chains. -/
noncomputable def orderedSimplicialChainComplexXLinearEquiv (n : ℕ) :
    (orderedSimplicialChainComplex K R).X n ≃ₗ[R] OrderedSimplicialChain K R n :=
  (eqToIso (orderedSimplicialChainComplex_X R n)).toLinearEquiv

/-- Under the canonical identification with concrete chains, the chain-complex differential is
the ordered simplicial boundary. -/
theorem orderedSimplicialChainComplexXLinearEquiv_d_apply (n : ℕ)
    (x : (orderedSimplicialChainComplex K R).X (n + 1)) :
    orderedSimplicialChainComplexXLinearEquiv R n
        ((orderedSimplicialChainComplex K R).d (n + 1) n x) =
      OrderedSimplicialChain.boundary R n
        (orderedSimplicialChainComplexXLinearEquiv R (n + 1) x) := by
  rw [orderedSimplicialChainComplex_d]
  cases orderedSimplicialChainComplex_X (K := K) R n
  cases orderedSimplicialChainComplex_X (K := K) R (n + 1)
  rfl

/-- The ordered `n`-chains vanish when every face of `K` has at most `n` vertices: an `n`-cell has
`n + 1` vertices. -/
theorem isZero_orderedSimplicialChainComplex_X {n : ℕ} (h : ∀ σ ∈ K, σ.card ≤ n) :
    Limits.IsZero ((orderedSimplicialChainComplex K R).X n) := by
  have : IsEmpty (_root_.AbstractSimplicialComplex.RealizationCell K n) :=
    ⟨fun c ↦ by have := h _ c.val.property; have := c.property; omega⟩
  rw [orderedSimplicialChainComplex_X, ModuleCat.isZero_iff_subsingleton]
  infer_instance

/-- The ordered `n`-chains of a complex on a finite vertex type form a finitely generated
module. -/
instance [Finite ι] (n : ℕ) : Module.Finite R ((orderedSimplicialChainComplex K R).X n) := by
  rw [orderedSimplicialChainComplex_X]
  exact inferInstanceAs (Module.Finite R (OrderedSimplicialChain K R n))

/-- The ordered `n`-chains of a complex are a free module whose rank is the number of faces with
`n + 1` vertices. When there are infinitely many such faces, both sides are the junk value `0`. -/
theorem finrank_orderedSimplicialChainComplex_X [StrongRankCondition R] (n : ℕ) :
    Module.finrank R ((orderedSimplicialChainComplex K R).X n) =
      {σ | σ ∈ K ∧ σ.card = n + 1}.ncard := by
  rw [orderedSimplicialChainComplex_X, ← _root_.AbstractSimplicialComplex.card_realizationCell]
  exact Module.finrank_eq_nat_card_basis Finsupp.basisSingleOne

/-- A short complex of modules whose first map is the differential `X (n + 1) ⟶ X n` of the
ordered chain complex is exact exactly when every `n`-chain killed by its second map is a
boundary. Here the second map is read on chains as `g'`, through an isomorphism `e` of its
target. -/
theorem exact_orderedSimplicialChainComplex_d_iff {n : ℕ} {M N : ModuleCat.{max u v} R}
    {g : (orderedSimplicialChainComplex K R).X n ⟶ M}
    (w : (orderedSimplicialChainComplex K R).d (n + 1) n ≫ g = 0) (e : M ≅ N)
    {g' : OrderedSimplicialChain K R n →ₗ[R] N}
    (hg : eqToHom (orderedSimplicialChainComplex_X R n).symm ≫ g ≫ e.hom = ModuleCat.ofHom g') :
    (ShortComplex.mk _ g w).Exact ↔
      ∀ z, g' z = 0 → ∃ y, OrderedSimplicialChain.boundary R n y = z := by
  have hb : ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R n) =
      eqToHom (orderedSimplicialChainComplex_X R (n + 1)).symm ≫
        (orderedSimplicialChainComplex K R).d (n + 1) n ≫
          eqToHom (orderedSimplicialChainComplex_X R n) := by
    simp
  let S : ShortComplex (ModuleCat.{max u v} R) :=
    ShortComplex.mk (ModuleCat.ofHom (OrderedSimplicialChain.boundary (K := K) R n))
      (ModuleCat.ofHom g') (by
        rw [hb, ← hg]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          reassoc_of% w, Limits.zero_comp, Limits.comp_zero])
  rw [ShortComplex.exact_iff_of_iso (S₂ := S) (ShortComplex.isoMk
      (eqToIso (orderedSimplicialChainComplex_X R (n + 1)))
      (eqToIso (orderedSimplicialChainComplex_X R n)) e (by simp [S]) (by simp [S, ← hg])),
    ShortComplex.moduleCat_exact_iff]
  simp only [S, ModuleCat.hom_ofHom]

section Hom

variable {κ : Type u} [LinearOrder κ] {L : _root_.AbstractSimplicialComplex κ}

/-- The morphism from the object in degree `n` of the ordered chain complex of `K` to the object
in degree `m` of that of `L` given by a linear map of ordered chains. -/
def orderedSimplicialChainComplexXHomOfLinearMap {n m : ℕ}
    (f : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R m) :
    (orderedSimplicialChainComplex K R).X n ⟶ (orderedSimplicialChainComplex L R).X m :=
  eqToHom (orderedSimplicialChainComplex_X R n) ≫ ModuleCat.ofHom f ≫
    eqToHom (orderedSimplicialChainComplex_X R m).symm

/-- The morphism given by a linear map of ordered chains is that linear map, conjugated by the
identifications of the objects with the free modules on cells. This is the simp normal form, the
same form in which `orderedSimplicialChainComplex_d` states the differential. -/
@[simp]
theorem orderedSimplicialChainComplexXHomOfLinearMap_def {n m : ℕ}
    (f : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R m) :
    orderedSimplicialChainComplexXHomOfLinearMap R f =
      eqToHom (orderedSimplicialChainComplex_X R n) ≫ ModuleCat.ofHom f ≫
        eqToHom (orderedSimplicialChainComplex_X R m).symm :=
  (rfl)

/-- The differential of the ordered simplicial chain complex is the morphism given by the
alternating simplicial boundary. -/
theorem orderedSimplicialChainComplex_d_eq_xHomOfLinearMap (n : ℕ) :
    (orderedSimplicialChainComplex K R).d (n + 1) n =
      orderedSimplicialChainComplexXHomOfLinearMap R (OrderedSimplicialChain.boundary R n) := by
  rw [orderedSimplicialChainComplex_d, orderedSimplicialChainComplexXHomOfLinearMap_def]

/-- Composing the morphisms given by linear maps of ordered chains gives the morphism given by
the composed linear map. -/
theorem orderedSimplicialChainComplexXHomOfLinearMap_comp {μ : Type u} [LinearOrder μ]
    {P : _root_.AbstractSimplicialComplex μ} {n m k : ℕ}
    (f : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R m)
    (g : OrderedSimplicialChain L R m →ₗ[R] OrderedSimplicialChain P R k) :
    orderedSimplicialChainComplexXHomOfLinearMap R f ≫
        orderedSimplicialChainComplexXHomOfLinearMap R g =
      orderedSimplicialChainComplexXHomOfLinearMap R (g ∘ₗ f) := by
  simp [orderedSimplicialChainComplexXHomOfLinearMap_def, ModuleCat.ofHom_comp]

/-- The difference of the morphisms given by linear maps of ordered chains is the morphism given
by their difference. -/
theorem orderedSimplicialChainComplexXHomOfLinearMap_sub {n m : ℕ}
    (f g : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R m) :
    orderedSimplicialChainComplexXHomOfLinearMap R f -
        orderedSimplicialChainComplexXHomOfLinearMap R g =
      orderedSimplicialChainComplexXHomOfLinearMap R (f - g) := by
  have h : ModuleCat.ofHom (f - g) = ModuleCat.ofHom f - ModuleCat.ofHom g :=
    ModuleCat.hom_ext (by simp)
  rw [orderedSimplicialChainComplexXHomOfLinearMap_def,
    orderedSimplicialChainComplexXHomOfLinearMap_def,
    orderedSimplicialChainComplexXHomOfLinearMap_def, h, Preadditive.sub_comp, Preadditive.comp_sub]

/-- The sum of the morphisms given by linear maps of ordered chains is the morphism given by
their sum. -/
theorem orderedSimplicialChainComplexXHomOfLinearMap_add {n m : ℕ}
    (f g : OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R m) :
    orderedSimplicialChainComplexXHomOfLinearMap R f +
        orderedSimplicialChainComplexXHomOfLinearMap R g =
      orderedSimplicialChainComplexXHomOfLinearMap R (f + g) := by
  rw [orderedSimplicialChainComplexXHomOfLinearMap_def,
    orderedSimplicialChainComplexXHomOfLinearMap_def,
    orderedSimplicialChainComplexXHomOfLinearMap_def, ModuleCat.ofHom_add, Preadditive.add_comp,
    Preadditive.comp_add]

/-- The morphism of ordered simplicial chain complexes given in each degree by a linear map of
ordered chains that commutes with the boundary. -/
def orderedSimplicialChainComplexHomOfLinear
    (φ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n)
    (h : ∀ n, OrderedSimplicialChain.boundary R n ∘ₗ φ (n + 1) =
      φ n ∘ₗ OrderedSimplicialChain.boundary R n) :
    orderedSimplicialChainComplex K R ⟶ orderedSimplicialChainComplex L R where
  f n := orderedSimplicialChainComplexXHomOfLinearMap R (φ n)
  comm' i j hij := by
    subst i
    simp only [orderedSimplicialChainComplexXHomOfLinearMap_def, orderedSimplicialChainComplex_d,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 1
    simp only [← Category.assoc]
    congr 1
    exact ModuleCat.hom_ext (h j)

/-- In each degree the morphism built from linear maps of chains is that linear map. -/
@[simp]
theorem orderedSimplicialChainComplexHomOfLinear_f
    (φ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n)
    (h : ∀ n, OrderedSimplicialChain.boundary R n ∘ₗ φ (n + 1) =
      φ n ∘ₗ OrderedSimplicialChain.boundary R n) (n : ℕ) :
    (orderedSimplicialChainComplexHomOfLinear R φ h).f n =
      orderedSimplicialChainComplexXHomOfLinearMap R (φ n) :=
  (rfl)

/-- The identity linear maps of chains give the identity morphism. -/
@[simp]
theorem orderedSimplicialChainComplexHomOfLinear_id
    (h : ∀ n, OrderedSimplicialChain.boundary R n ∘ₗ LinearMap.id =
      LinearMap.id ∘ₗ OrderedSimplicialChain.boundary (K := K) R n) :
    orderedSimplicialChainComplexHomOfLinear R (fun _ ↦ LinearMap.id) h = 𝟙 _ := by
  ext n : 1
  simp

/-- Composing morphisms built from linear maps of chains gives the morphism built from the
composed linear maps. -/
theorem orderedSimplicialChainComplexHomOfLinear_comp {μ : Type u} [LinearOrder μ]
    {P : _root_.AbstractSimplicialComplex μ}
    (φ : ∀ n, OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R n)
    (hφ : ∀ n, OrderedSimplicialChain.boundary R n ∘ₗ φ (n + 1) =
      φ n ∘ₗ OrderedSimplicialChain.boundary R n)
    (ψ : ∀ n, OrderedSimplicialChain L R n →ₗ[R] OrderedSimplicialChain P R n)
    (hψ : ∀ n, OrderedSimplicialChain.boundary R n ∘ₗ ψ (n + 1) =
      ψ n ∘ₗ OrderedSimplicialChain.boundary R n) :
    orderedSimplicialChainComplexHomOfLinear R φ hφ ≫
        orderedSimplicialChainComplexHomOfLinear R ψ hψ =
      orderedSimplicialChainComplexHomOfLinear R (fun n ↦ ψ n ∘ₗ φ n) fun n ↦ by
        rw [← LinearMap.comp_assoc, hψ, LinearMap.comp_assoc, hφ, LinearMap.comp_assoc] := by
  ext n : 1
  simp only [HomologicalComplex.comp_f, orderedSimplicialChainComplexHomOfLinear_f,
    orderedSimplicialChainComplexXHomOfLinearMap_comp]

end Hom

section Augmentation

variable (K) (R : Type u) [Ring R]

/-- The **augmentation** of the ordered chain complex: the chain map to `R`, placed in degree
`0`, that sums the coefficients of a `0`-chain. -/
def orderedSimplicialChainComplexAugmentation :
    orderedSimplicialChainComplex K R ⟶ (ChainComplex.single₀ (ModuleCat.{u} R)).obj
      (ModuleCat.of R R) :=
  ((orderedSimplicialChainComplex K R).toSingle₀Equiv _).symm
    ⟨eqToHom (orderedSimplicialChainComplex_X R 0) ≫
      ModuleCat.ofHom (linearCombination R fun _ ↦ (1 : R)), by
      simp [orderedSimplicialChainComplex_d, ← ModuleCat.ofHom_comp,
        OrderedSimplicialChain.augmentation_comp_boundary]⟩

/-- In degree `0` the augmentation sums the coefficients. -/
@[simp]
theorem orderedSimplicialChainComplexAugmentation_f_zero :
    (orderedSimplicialChainComplexAugmentation K R).f 0 =
      eqToHom (orderedSimplicialChainComplex_X R 0) ≫
        ModuleCat.ofHom (linearCombination R fun _ ↦ (1 : R)) ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.down ℕ) 0 (ModuleCat.of R R)).inv := by
  simp [orderedSimplicialChainComplexAugmentation, ChainComplex.toSingle₀Equiv]

end Augmentation

end TauCeti
