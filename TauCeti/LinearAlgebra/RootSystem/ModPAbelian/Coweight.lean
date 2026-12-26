/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Chamber
public import TauCeti.LinearAlgebra.RootSystem.Dominance
public import TauCeti.LinearAlgebra.RootSystem.ModPAbelian.Type
import TauCeti.LinearAlgebra.RootSystem.Base.CorootBasis

/-!
# Coweights of mod-`p` abelian type and the dominance test

Let `b` be a base of a root datum all of whose simple factors are classical. To say which dominant
coweights are of mod `p` abelian type, one chooses for each simple factor one of the families of
`TauCeti.ModPAbelianType` and identifies the simple roots of the factor with the nodes of its
diagram. Such a choice is a `RootPairing.Base.ModPAbelianLabelling`. It is data, not a property: in
type `D` it decides between `D^ℝ` and `D^ℍ`, and in type `D₄` it also decides which of the three
end nodes is the first one.

The coweights of mod `p` abelian type for a labelling form an additive monoid, so a sum of minuscule
coweights that belong to it again belongs to it. This is how these coweights arise: the special
fibre of a local model for a group obtained by restriction of scalars is governed by the sum of the
cocharacters at the embeddings of the ramified extension.

The main theorem compares coweights in the coroot order, where `ν ≤ μ` means that `μ - ν` is a
combination of simple coroots with natural coefficients. If `μ` is of mod `p` abelian type and `ν`
is a dominant coweight in the same coset of the coroot lattice, then `ν ≤ μ` holds as soon as
`⟨ν, ωᵢ⟩ ≤ ⟨μ, ωᵢ⟩` for the fundamental weights `ωᵢ` at the test nodes. The fundamental weights need
not be characters of the group, for instance for an adjoint group. The theorem is therefore stated
for the coefficients of `μ - ν` in the simple coroots, and for weights that are positive multiples
of the fundamental weights on the coroots.

## Main definitions

* `RootPairing.Base.ModPAbelianLabelling`: an identification of the Dynkin diagram of a base with a
  disjoint union of diagrams of mod-`p` abelian types.
* `RootPairing.Base.ModPAbelianLabelling.cocharacterNodes` and
  `RootPairing.Base.ModPAbelianLabelling.testNodes`: the nodes of the family, and the test nodes.
* `RootPairing.Base.ModPAbelianLabelling.modPAbelianCoweights`: the additive monoid of coweights of
  mod `p` abelian type.
* `RootPairing.Base.ModPAbelianLabelling.ofEquiv`: the labelling of an irreducible diagram.

## Main results

* `RootPairing.Base.ModPAbelianLabelling.mem_modPAbelianCoweights_iff_forall_node`: membership is
  tested one simple factor at a time.
* `RootPairing.Base.ModPAbelianLabelling.mem_modPAbelianCoweights_iff_exists_nat`: for an adjoint
  group, the members are the natural combinations of the fundamental coweights at the nodes of the
  family.
* `RootPairing.Base.ModPAbelianLabelling.rootLE_flip_iff_forall_mem_testNodes` and
  `RootPairing.Base.ModPAbelianLabelling.rootLE_flip_iff_of_mem_modPAbelianCoweights`: the test
  nodes decide the coroot order below a coweight of mod `p` abelian type.

## References

* M. Kisin, G. Pappas, R. Zhou, *Integral models of Shimura varieties with parahoric level
  structure, II*, Definition 4.1.2 and §4.2.15.
-/

public section

open TauCeti
open scoped Matrix

namespace RootPairing.Base

/-- A **mod-`p` abelian labelling** of a base identifies its simple roots with the nodes of a family
of mod-`p` abelian types, so that the Cartan matrix is block diagonal with the standard Cartan
matrices as blocks. Validity of the types makes the blocks irreducible, so that they are the simple
factors. If all the irreducible components of a root datum are classical, a choice of a type for
each of them gives a labelling; see `RootPairing.Base.modPAbelianLabellingOfComponents`. -/
structure ModPAbelianLabelling {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] (b : P.Base)
    (κ : Type*) where
  /-- The mod-`p` abelian type of each block. -/
  type : κ → ModPAbelianType
  /-- The types occur in the Cartan-Killing classification. -/
  valid (k : κ) : (type k).dynkinType.Valid
  /-- The node corresponding to a simple root. -/
  node : b.support ≃ Σ k, Fin (type k).dynkinType.rank
  /-- Within a block, the Cartan matrix is the standard one. -/
  cartanMatrix_node_symm (k : κ) (i j : Fin (type k).dynkinType.rank) :
    b.cartanMatrix (node.symm ⟨k, i⟩) (node.symm ⟨k, j⟩) = (type k).dynkinType.cartanMatrix i j
  /-- Simple roots in different blocks are orthogonal. -/
  cartanMatrix_node_symm_of_ne {k l : κ} (h : k ≠ l) (i : Fin (type k).dynkinType.rank)
    (j : Fin (type l).dynkinType.rank) : b.cartanMatrix (node.symm ⟨k, i⟩) (node.symm ⟨l, j⟩) = 0

namespace ModPAbelianLabelling

section General

variable {ι R M N κ : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} [P.IsCrystallographic] {b : P.Base}

attribute [simp] cartanMatrix_node_symm

/-- The labelling of an irreducible diagram by a single mod-`p` abelian type, given by an
identification of the simple roots with the nodes that matches the Cartan matrices. It is exposed
because its field `type` occurs in the type of its field `node`. -/
@[expose] def ofEquiv (t : ModPAbelianType) (ht : t.dynkinType.Valid)
    (e : b.support ≃ Fin t.dynkinType.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.dynkinType.cartanMatrix (e i) (e j)) :
    b.ModPAbelianLabelling Unit where
  type _ := t
  valid _ := ht
  node := e.trans (Equiv.uniqueSigma fun _ : Unit ↦ Fin t.dynkinType.rank).symm
  cartanMatrix_node_symm k i j := by simp [he, Equiv.uniqueSigma]
  cartanMatrix_node_symm_of_ne h := (h (Subsingleton.elim _ _)).elim

variable (L : b.ModPAbelianLabelling κ)

/-- The simple roots whose fundamental coweights generate the coweights of mod `p` abelian type. -/
def cocharacterNodes : Finset b.support :=
  {i | (L.node i).2 ∈ (L.type (L.node i).1).cocharacterNodes}

/-- The simple roots whose fundamental weights test the coroot order below a coweight of mod `p`
abelian type. -/
def testNodes : Finset b.support :=
  {i | (L.node i).2 ∈ (L.type (L.node i).1).testNodes}

theorem mem_cocharacterNodes {i : b.support} :
    i ∈ L.cocharacterNodes ↔ (L.node i).2 ∈ (L.type (L.node i).1).cocharacterNodes :=
  Finset.mem_filter_univ i

theorem mem_testNodes {i : b.support} :
    i ∈ L.testNodes ↔ (L.node i).2 ∈ (L.type (L.node i).1).testNodes :=
  Finset.mem_filter_univ i

section OfEquiv

variable (t : ModPAbelianType) (ht : t.dynkinType.Valid) (e : b.support ≃ Fin t.dynkinType.rank)
  (he : ∀ i j, b.cartanMatrix i j = t.dynkinType.cartanMatrix (e i) (e j))

-- `(rfl)`, not `rfl`: as a `dsimp` lemma this would rewrite the type of the field `node`, and then
-- the lemmas on `node` below would not apply.
@[simp]
theorem type_ofEquiv (k : Unit) : (ofEquiv t ht e he).type k = t := (rfl)

/-- The node of a simple root in `RootPairing.Base.ModPAbelianLabelling.ofEquiv` is the given
one. -/
@[simp]
theorem node_ofEquiv (i : b.support) : (ofEquiv t ht e he).node i = ⟨(), e i⟩ := rfl

/-- The simple root at a node in `RootPairing.Base.ModPAbelianLabelling.ofEquiv` is the given
one. -/
@[simp]
theorem node_symm_ofEquiv (k : Unit) (j : Fin t.dynkinType.rank) :
    (ofEquiv t ht e he).node.symm ⟨k, j⟩ = e.symm j := rfl

@[simp]
theorem mem_cocharacterNodes_ofEquiv {i : b.support} :
    i ∈ (ofEquiv t ht e he).cocharacterNodes ↔ e i ∈ t.cocharacterNodes :=
  (ofEquiv t ht e he).mem_cocharacterNodes

@[simp]
theorem mem_testNodes_ofEquiv {i : b.support} :
    i ∈ (ofEquiv t ht e he).testNodes ↔ e i ∈ t.testNodes :=
  (ofEquiv t ht e he).mem_testNodes

end OfEquiv

@[simp]
theorem node_symm_mem_cocharacterNodes {k : κ} {i : Fin (L.type k).dynkinType.rank} :
    L.node.symm ⟨k, i⟩ ∈ L.cocharacterNodes ↔ i ∈ (L.type k).cocharacterNodes := by
  rw [mem_cocharacterNodes, Equiv.apply_symm_apply]

@[simp]
theorem node_symm_mem_testNodes {k : κ} {i : Fin (L.type k).dynkinType.rank} :
    L.node.symm ⟨k, i⟩ ∈ L.testNodes ↔ i ∈ (L.type k).testNodes := by
  rw [mem_testNodes, Equiv.apply_symm_apply]

/-- A sum over the simple roots of a function that vanishes outside one block is the sum over the
nodes of that block. -/
theorem sum_eq_sum_node_symm {A : Type*} [AddCommMonoid A] {f : b.support → A} {k : κ}
    (hf : ∀ l ≠ k, ∀ j, f (L.node.symm ⟨l, j⟩) = 0) :
    ∑ i, f i = ∑ j, f (L.node.symm ⟨k, j⟩) := by
  refine (Fintype.sum_of_injective (fun j ↦ L.node.symm ⟨k, j⟩)
    (L.node.symm.injective.comp sigma_mk_injective) _ _ (fun j hj ↦ ?_) fun j ↦ rfl).symm
  obtain ⟨⟨l, j⟩, rfl⟩ := L.node.symm.surjective j
  refine hf l ?_ j
  rintro rfl
  exact hj ⟨j, rfl⟩

/-- A combination with coefficients in a row of the Cartan matrix involves only the entries in the
block of the row. -/
theorem sum_cartanMatrix_node_symm_smul {A : Type*} [AddCommGroup A] (c : b.support → A) (k : κ)
    (i : Fin (L.type k).dynkinType.rank) :
    ∑ j, b.cartanMatrix (L.node.symm ⟨k, i⟩) j • c j =
      ∑ j, (L.type k).dynkinType.cartanMatrix i j • c (L.node.symm ⟨k, j⟩) := by
  rw [L.sum_eq_sum_node_symm fun l hl j ↦ by
    rw [L.cartanMatrix_node_symm_of_ne hl.symm, zero_smul]]
  simp only [L.cartanMatrix_node_symm]

/-- A row of the Cartan matrix, evaluated at a vector, involves only the coordinates in its
block. -/
theorem cartanMatrix_mulVec_node_symm (x : b.support → ℤ) (k : κ)
    (i : Fin (L.type k).dynkinType.rank) :
    (b.cartanMatrix *ᵥ x) (L.node.symm ⟨k, i⟩) =
      ((L.type k).dynkinType.cartanMatrix *ᵥ fun j ↦ x (L.node.symm ⟨k, j⟩)) i := by
  simpa only [smul_eq_mul, Matrix.mulVec, dotProduct] using L.sum_cartanMatrix_node_symm_smul x k i

/-- **The test nodes detect nonnegativity.** An integral vector `x` that is nonnegative at the test
nodes, and whose product with the Cartan matrix is nonpositive outside the nodes of the family, is
nonnegative. -/
theorem nonneg_of_forall_mem_testNodes {x : b.support → ℤ}
    (hx : ∀ i ∉ L.cocharacterNodes, (b.cartanMatrix *ᵥ x) i ≤ 0)
    (htest : ∀ i ∈ L.testNodes, 0 ≤ x i) (i : b.support) : 0 ≤ x i := by
  obtain ⟨⟨k, i⟩, rfl⟩ := L.node.symm.surjective i
  exact (L.type k).nonneg_of_forall_mem_testNodes
    (fun j hj ↦ L.cartanMatrix_mulVec_node_symm x k j ▸
      hx _ (L.node_symm_mem_cocharacterNodes.not.mpr hj))
    (fun j hj ↦ htest _ (L.node_symm_mem_testNodes.mpr hj)) i

section Order

variable [PartialOrder R] [IsStrictOrderedRing R] {μ ν : N}

/-- **The dominance test in coordinates.** Let `x` be the coefficients of `μ - ν` in the simple
coroots, and suppose that `⟨αᵢ, μ⟩ ≤ ⟨αᵢ, ν⟩` at every simple root outside the nodes of the family.
Then `ν ≤ μ` in the coroot order exactly when `x` is nonnegative at the test nodes.

The hypothesis on the simple roots holds when `μ` is of mod `p` abelian type and `ν` is dominant
(`RootPairing.Base.ModPAbelianLabelling.root'_le_root'_of_notMem_cocharacterNodes`). -/
theorem rootLE_flip_iff_forall_mem_testNodes {x : b.support → ℤ}
    (hx : μ - ν = ∑ i, x i • P.coroot i)
    (h : ∀ i ∉ L.cocharacterNodes, P.root' i μ ≤ P.root' i ν) :
    P.flip.rootLE b.flip ν μ ↔ ∀ i ∈ L.testNodes, 0 ≤ x i := by
  rw [P.rootLE_flip_iff_forall_nonneg_of_sub_eq b hx]
  refine ⟨fun hx i _ ↦ hx i, L.nonneg_of_forall_mem_testNodes fun i hi ↦ ?_⟩
  have hi := sub_nonpos.mpr (h i hi)
  rw [← map_sub, hx, b.root'_sum_zsmul_coroot] at hi
  exact_mod_cast hi

/-- **The dominance test by weights.** Let `μ` and `ν` be coweights in the same coset of the coroot
lattice, with `⟨αᵢ, μ⟩ ≤ ⟨αᵢ, ν⟩` at every simple root outside the nodes of the family. For each
test node `i` let `ωᵢ` be a weight that is a positive multiple `cᵢ` of the `i`-th fundamental weight
on the simple coroots. Then `ν ≤ μ` in the coroot order exactly when `⟨ν, ωᵢ⟩ ≤ ⟨μ, ωᵢ⟩` for every
test node `i`. -/
theorem rootLE_flip_iff_forall_toLinearMap_le [DecidableEq ι]
    (hμν : μ - ν ∈ P.corootSpan ℤ)
    (h : ∀ i ∉ L.cocharacterNodes, P.root' i μ ≤ P.root' i ν)
    {ω : b.support → M} {c : b.support → R} (hc : ∀ i ∈ L.testNodes, 0 < c i)
    (hω : ∀ i ∈ L.testNodes, ∀ j : b.support, P.coroot' j (ω i) = if i = j then c i else 0) :
    P.flip.rootLE b.flip ν μ ↔
      ∀ i ∈ L.testNodes, P.toLinearMap (ω i) ν ≤ P.toLinearMap (ω i) μ := by
  obtain ⟨x, hx⟩ := b.mem_corootSpan_int_iff_exists.mp hμν
  rw [L.rootLE_flip_iff_forall_mem_testNodes hx h]
  refine forall₂_congr fun i hi ↦ ?_
  have : P.toLinearMap (ω i) (∑ j, x j • P.coroot j) = x i * c i := by
    simp only [map_sum, map_zsmul]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ ?_) (by simp)]
    · rw [← LinearMap.flip_apply, hω i hi, ite_eq_left rfl, zsmul_eq_mul]
    · rw [← LinearMap.flip_apply, hω i hi, ite_eq_right hj.symm, smul_zero]
  rw [← sub_nonneg (a := P.toLinearMap (ω i) μ), ← map_sub, hx, this]
  refine ⟨fun h ↦ mul_nonneg (Int.cast_nonneg h) (hc i hi).le, fun h ↦ not_lt.mp fun hneg ↦ ?_⟩
  exact (mul_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hneg) (hc i hi)).not_ge h

end Order

end General

section RootDatum

variable {ι X Y κ : Type*} [AddCommGroup X] [AddCommGroup Y] {P : RootPairing ι ℤ X Y}
  {b : P.Base} (L : b.ModPAbelianLabelling κ)

/-- **The coweights of mod `p` abelian type** for a labelling of a based root datum: the dominant
coweights that vanish on every simple root outside `L.cocharacterNodes`. For an adjoint group these
are the natural combinations of the fundamental coweights at the nodes of the family
(`RootPairing.Base.ModPAbelianLabelling.mem_modPAbelianCoweights_iff_exists_nat`). They form an
additive monoid. -/
def modPAbelianCoweights : AddSubmonoid Y where
  carrier := {y | (∀ i : b.support, 0 ≤ P.root' i y) ∧ ∀ i ∉ L.cocharacterNodes, P.root' i y = 0}
  zero_mem' := by simp
  add_mem' hx hy := ⟨fun i ↦ by simpa only [map_add] using add_nonneg (hx.1 i) (hy.1 i),
    fun i hi ↦ by simp only [map_add, hx.2 i hi, hy.2 i hi, add_zero]⟩

@[simp]
theorem mem_modPAbelianCoweights {y : Y} :
    y ∈ L.modPAbelianCoweights ↔
      (∀ i : b.support, 0 ≤ P.root' i y) ∧ ∀ i ∉ L.cocharacterNodes, P.root' i y = 0 := Iff.rfl

/-- **Membership is tested one simple factor at a time**: at each block `k` the coweight is
nonnegative on the simple roots, and vanishes on those outside the nodes of the type of `k`. -/
theorem mem_modPAbelianCoweights_iff_forall_node {y : Y} :
    y ∈ L.modPAbelianCoweights ↔ ∀ (k : κ) (i : Fin (L.type k).dynkinType.rank),
      0 ≤ P.root' (L.node.symm ⟨k, i⟩) y ∧
        (i ∉ (L.type k).cocharacterNodes → P.root' (L.node.symm ⟨k, i⟩) y = 0) := by
  simp only [mem_modPAbelianCoweights, ← forall_and, L.node.symm.surjective.forall, Sigma.forall,
    node_symm_mem_cocharacterNodes]

variable {L}

/-- A coweight of mod `p` abelian type is dominant. -/
theorem mem_dominantChamber_of_mem_modPAbelianCoweights {y : Y}
    (hy : y ∈ L.modPAbelianCoweights) : y ∈ dominantChamber P.flip b.flip :=
  (mem_dominantChamber_flip_iff _ _ _).mpr fun i hi ↦ (L.mem_modPAbelianCoweights.mp hy).1 ⟨i, hi⟩

/-- Outside the nodes of the family, a coweight of mod `p` abelian type pairs with the simple roots
to at most the values of any dominant coweight. -/
theorem root'_le_root'_of_notMem_cocharacterNodes {μ ν : Y} (hμ : μ ∈ L.modPAbelianCoweights)
    (hν : ν ∈ dominantChamber P.flip b.flip) {i : b.support} (hi : i ∉ L.cocharacterNodes) :
    P.root' i μ ≤ P.root' i ν :=
  ((L.mem_modPAbelianCoweights.mp hμ).2 i hi).trans_le
    ((mem_dominantChamber_flip_iff _ _ _).mp hν i i.property)

/-- **The fundamental coweights at the nodes of the family are of mod `p` abelian type.** -/
theorem mem_modPAbelianCoweights_of_root'_eq [DecidableEq ι] {y : Y} {i : b.support}
    (hi : i ∈ L.cocharacterNodes) (hy : ∀ j : b.support, P.root' j y = if j = i then 1 else 0) :
    y ∈ L.modPAbelianCoweights := by
  refine L.mem_modPAbelianCoweights.mpr ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
  · rw [hy]
    split_ifs <;> simp
  · rw [hy, ite_eq_right (ne_of_mem_of_not_mem hi hj).symm]

/-- **The coweights of mod `p` abelian type of an adjoint group** are the combinations, with natural
coefficients, of the fundamental coweights at the nodes of the family. -/
theorem mem_modPAbelianCoweights_iff_exists_nat [DecidableEq ι] (hP : P.rootSpan ℤ = ⊤)
    {ϖ : b.support → Y} (hϖ : ∀ i j : b.support, P.root' i (ϖ j) = if i = j then 1 else 0) {y : Y} :
    y ∈ L.modPAbelianCoweights ↔
      ∃ n : b.support → ℕ, (∀ i ∉ L.cocharacterNodes, n i = 0) ∧ y = ∑ i, n i • ϖ i := by
  constructor
  · rw [mem_modPAbelianCoweights]
    rintro ⟨hdom, hzero⟩
    refine ⟨fun i ↦ (P.root' i y).toNat, fun i hi ↦ by simp [hzero i hi], ?_⟩
    have h (i : b.support) :
        P.root' i y = P.root' i (∑ j : b.support, (P.root' j y).toNat • ϖ j) := by
      simp [hϖ, hdom i]
    apply P.toLinearMap.flip.toPerfPair.injective
    refine LinearMap.ext_on (b.span_root_support.trans hP) ?_
    rintro _ ⟨i, hi, rfl⟩
    simpa using h ⟨i, hi⟩
  · rintro ⟨n, hn, rfl⟩
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ L.cocharacterNodes
    · exact nsmul_mem (mem_modPAbelianCoweights_of_root'_eq hi fun j ↦ hϖ j i) _
    · rw [hn i hi, zero_smul]
      exact zero_mem _

/-- **The coroot order below a coweight of mod `p` abelian type is decided at the test nodes.** Let
`μ` be of mod `p` abelian type and let `ν` be a dominant coweight in the same coset of the coroot
lattice. For each test node `i` let `ωᵢ` be a character that is a positive multiple `cᵢ` of the
`i`-th fundamental weight on the simple coroots, for instance the fundamental weight itself if it is
a character. Then `ν ≤ μ` in the coroot order exactly when `⟨ν, ωᵢ⟩ ≤ ⟨μ, ωᵢ⟩` for every test node
`i`. -/
theorem rootLE_flip_iff_of_mem_modPAbelianCoweights [DecidableEq ι] {μ ν : Y}
    (hμ : μ ∈ L.modPAbelianCoweights) (hν : ν ∈ dominantChamber P.flip b.flip)
    (hμν : μ - ν ∈ P.corootSpan ℤ) {ω : b.support → X} {c : b.support → ℤ}
    (hc : ∀ i ∈ L.testNodes, 0 < c i)
    (hω : ∀ i ∈ L.testNodes, ∀ j : b.support, P.coroot' j (ω i) = if i = j then c i else 0) :
    P.flip.rootLE b.flip ν μ ↔
      ∀ i ∈ L.testNodes, P.toLinearMap (ω i) ν ≤ P.toLinearMap (ω i) μ :=
  L.rootLE_flip_iff_forall_toLinearMap_le hμν
    (fun _ hi ↦ root'_le_root'_of_notMem_cocharacterNodes hμ hν hi) hc hω

end RootDatum

end ModPAbelianLabelling

end RootPairing.Base
