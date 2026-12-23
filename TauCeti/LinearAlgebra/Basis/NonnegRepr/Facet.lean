/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Pi
import TauCeti.LinearAlgebra.Basis.Basic

/-!
# Bases defining a common face in the dual space

The inequalities `0 ≤ φ (b k)` cut out a chamber in the dual space. If two such chambers
share a face, the corresponding normal spans agree. Modulo this span, the
remaining basis vectors agree up to reindexing and positive scaling.

`Module.Basis.exists_equiv_of_dualFacet_eq` gives the change of coordinates directly.
As in `Module.Basis.exists_equiv_apply_eq_of_repr_nonneg`, one reads the coordinates of
one basis in itself through the other. Here the rows of the normal vectors can have
arbitrary signs. Their contributions to the free coordinates vanish because the faces agree.
`Module.Basis.exists_equiv_of_dualFace_eq` extends any matching of the normal indices to
a matching of the bases with positive diagonal entries on the free coordinates.

If each facet lies in a facet of an opposite neighbour, distinct facets of a chamber
lead to distinct neighbours (`TauCeti.injective_of_dualFacet_subset`). In a finite family
each chamber therefore has finitely many facets (`TauCeti.finite_of_dualFacet_subset`).
-/

public section

namespace Module.Basis

variable {ι κ R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  (b : Basis ι R M) (c : Basis κ R M) {i : ι} {j : κ} {s : Set ι} {t : Set κ}

section Facet

variable [LE R]

/-- The closed face of the dual chamber cut out by vanishing on the vectors indexed by `s`. -/
def dualFace (s : Set ι) : Set (M →ₗ[R] R) :=
  {φ | (∀ i ∈ s, φ (b i) = 0) ∧ ∀ k, 0 ≤ φ (b k)}

@[simp] theorem mem_dualFace_iff {φ : M →ₗ[R] R} :
    φ ∈ b.dualFace s ↔ (∀ i ∈ s, φ (b i) = 0) ∧ ∀ k, 0 ≤ φ (b k) := (Iff.rfl)

/-- The closed facet of the dual chamber of `b` on which evaluation at `b i` vanishes. -/
def dualFacet (i : ι) : Set (M →ₗ[R] R) :=
  {φ | φ (b i) = 0 ∧ ∀ k, 0 ≤ φ (b k)}

@[simp] theorem mem_dualFacet_iff {φ : M →ₗ[R] R} :
    φ ∈ b.dualFacet i ↔ φ (b i) = 0 ∧ ∀ k, 0 ≤ φ (b k) := (Iff.rfl)

@[simp] theorem dualFace_singleton (i : ι) : b.dualFace {i} = b.dualFacet i := by
  ext φ
  simp

/-- Reindexing transports a face by pulling back its vanishing indices. -/
@[simp] theorem dualFace_reindex (e : ι ≃ κ) (t : Set κ) :
    (b.reindex e).dualFace t = b.dualFace (e.symm '' t) := by
  ext φ
  simp [e.symm.surjective.forall]

/-- Reindexing transports the distinguished facet with its index. -/
@[simp] theorem dualFacet_reindex (e : ι ≃ κ) (j : κ) :
    (b.reindex e).dualFacet j = b.dualFacet (e.symm j) := by
  rw [← dualFace_singleton, dualFace_reindex, Set.image_singleton, dualFace_singleton]

end Facet

/-- If `v` has nonnegative coordinates, every point of the smallest face through `x`
is nonnegative on `v` and vanishes on it whenever `x` does. -/
theorem apply_of_mem_dualFace_of_repr_nonneg [PartialOrder R] [IsOrderedAddMonoid R]
    [PosMulStrictMono R] (a : Basis ι R M)
    {x y : Dual R M} {v : M} (hx : ∀ i, 0 ≤ x (a i))
    (hy : y ∈ a.dualFace {i | x (a i) = 0}) (hv : ∀ i, 0 ≤ a.repr v i) :
    0 ≤ x v ∧ 0 ≤ y v ∧ (x v = 0 → y v = 0) := by
  rw [mem_dualFace_iff] at hy
  have he (z : Dual R M) : z v = ∑ i ∈ (a.repr v).support, a.repr v i * z (a i) := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, smul_eq_mul]
      using congrArg z (a.linearCombination_repr v).symm
  have hn (i) (_ : i ∈ (a.repr v).support) := mul_nonneg (hv i) (hx i)
  rw [he x, he y]
  refine ⟨Finset.sum_nonneg hn, Finset.sum_nonneg fun i _ ↦ mul_nonneg (hv i) (hy.2 i), ?_⟩
  intro h
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hn).mp h i hi
  have hxi : x (a i) = 0 := by
    by_contra hne
    exact (mul_pos ((hv i).lt_of_ne (Finsupp.mem_support_iff.mp hi).symm)
      ((hx i).lt_of_ne (Ne.symm hne))).ne' hz
  rw [hy.1 i hxi, mul_zero]

/-- On a vector whose coordinates have one sign, nonnegativity and vanishing at `x`
pass to every point of the smallest face through `x` in this chamber. -/
theorem apply_of_mem_dualFace_of_repr_sign {R M : Type*} [Ring R] [PartialOrder R]
    [IsOrderedAddMonoid R] [PosMulStrictMono R] [AddCommGroup M] [Module R M]
    (a : Basis ι R M)
    {x y : Dual R M} {v : M} (hx : ∀ i, 0 ≤ x (a i))
    (hy : y ∈ a.dualFace {i | x (a i) = 0})
    (hv : (∀ i, 0 ≤ a.repr v i) ∨ ∀ i, a.repr v i ≤ 0) :
    (0 ≤ x v → 0 ≤ y v) ∧ (x v = 0 → y v = 0) := by
  rcases hv with hv | hv
  · obtain ⟨-, hn, hz⟩ := a.apply_of_mem_dualFace_of_repr_nonneg hx hy hv
    exact ⟨fun _ ↦ hn, hz⟩
  obtain ⟨hn, -, hz⟩ := a.apply_of_mem_dualFace_of_repr_nonneg hx hy
    (v := -v) (by simpa using hv)
  simp only [map_neg, neg_eq_zero, neg_nonneg] at hn hz
  exact ⟨fun h ↦ (hz (hn.antisymm h)).ge, hz⟩

/-- If `f` identifies the basis `d` with a subfamily of `b`, restriction takes the
corresponding closed facet onto the facet of `d`. The extension in the reverse direction
sets all omitted coordinates to zero. -/
theorem image_dualFacet {R M N : Type*} [CommSemiring R] [LE R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    (b : Basis ι R M) (d : Basis κ R N) (f : N →ₗ[R] M) (e : κ ↪ ι)
    (hf : ∀ k, f (d k) = b (e k)) (j : κ) :
    f.dualMap '' b.dualFacet (e j) = d.dualFacet j := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    rw [mem_dualFacet_iff] at hψ ⊢
    simp only [LinearMap.dualMap_apply, hf]
    exact ⟨hψ.1, fun k ↦ hψ.2 _⟩
  · intro hφ
    rw [mem_dualFacet_iff] at hφ
    let ψ := b.constr R (Function.extend e (φ ∘ d) 0)
    have he (k : κ) : ψ (b (e k)) = φ (d k) := by
      simp only [ψ, constr_basis, e.injective.extend_apply, Function.comp_apply]
    refine ⟨ψ, b.mem_dualFacet_iff.mpr ⟨(he j).trans hφ.1, fun i ↦ ?_⟩, d.ext fun k ↦ ?_⟩
    · have h₀ : (0 : R) ≤ 0 := by simpa only [hφ.1] using hφ.2 j
      rw [constr_basis]
      exact Function.extend_nonneg (g := φ ∘ d) hφ.2 (fun _ ↦ h₀) i
    · rw [LinearMap.dualMap_apply, hf, he]

section Flags

variable {P : Type*} {J : P → Type*} [LE R] (b : ∀ p, Basis (J p) R M)
  (τ : Equiv.Perm (Σ p, J p))

/-- Crossing a facet through `η` permutes the flags of the chambers containing `η`
whose distinguished vector is killed by `η`. A flag is a basis together with one
of its indices. The permutation `τ` is required to preserve the associated dual facet. -/
def dualFacetPerm (hf : ∀ u, (b u.1).dualFacet u.2 = (b (τ u).1).dualFacet (τ u).2)
    (η : M →ₗ[R] R) :
    Equiv.Perm (Σ p : {p // ∀ i, 0 ≤ η (b p i)}, {i // η (b p.val i) = 0}) :=
  let e := Equiv.subtypeSigmaEquivSigma (β := J) (p := fun p ↦ ∀ i, 0 ≤ η (b p i))
    (q := fun p i ↦ η (b p i) = 0)
  e.permCongr (τ.subtypeEquiv fun u ↦ by
    simpa only [Basis.mem_dualFacet_iff, and_comm] using Set.ext_iff.mp (hf u) η)

/-- Forgetting the incidence proofs recovers the original crossing of flags. -/
@[simp] theorem dualFacetPerm_apply
    (hf : ∀ u, (b u.1).dualFacet u.2 = (b (τ u).1).dualFacet (τ u).2) (η : M →ₗ[R] R)
    (u : Σ p : {p // ∀ i, 0 ≤ η (b p i)}, {i // η (b p.val i) = 0}) :
    (⟨(dualFacetPerm b τ hf η u).1.val, (dualFacetPerm b τ hf η u).2.val⟩ : Σ p, J p) =
      τ ⟨u.1.val, u.2.val⟩ := (rfl)

end Flags

section Coord

variable [Preorder R] [ZeroLEOneClass R]

/-- A coordinate outside the set of vanishing indices lies in the dual face. -/
theorem coord_mem_dualFace {k : ι} (hk : k ∉ s) : b.coord k ∈ b.dualFace s := by
  classical
  refine b.mem_dualFace_iff.mpr ⟨fun m hm ↦ ?_, fun m ↦ ?_⟩
  · simp [coord_apply, ne_of_mem_of_not_mem hm hk]
  simp only [coord_apply, repr_self, Finsupp.single_apply]
  split <;> simp

/-- In one chamber a face determines its vanishing indices. -/
@[simp] theorem dualFace_inj [Nontrivial R] {t : Set ι} :
    b.dualFace s = b.dualFace t ↔ s = t := by
  have aux {u v : Set ι} (h : b.dualFace u = b.dualFace v) : u ⊆ v := by
    intro k hk
    by_contra hn
    have hφ := b.coord_mem_dualFace hn
    rw [← h, mem_dualFace_iff] at hφ
    simpa [coord_apply] using hφ.1 k hk
  exact ⟨fun h ↦ Set.Subset.antisymm (aux h) (aux h.symm), congrArg _⟩

/-- Every coordinate other than the distinguished one lies in the facet. -/
theorem coord_mem_dualFacet {k : ι} (hk : k ≠ i) : b.coord k ∈ b.dualFacet i := by
  rw [← dualFace_singleton]
  exact b.coord_mem_dualFace hk

/-- Inclusion of dual faces reverses inclusion of their normal spans. -/
theorem span_image_le_of_dualFace_subset (h : b.dualFace s ⊆ c.dualFace t) :
    Submodule.span R (c '' t) ≤ Submodule.span R (b '' s) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl⟩
  refine b.mem_span_image_iff_repr_eq_zero.mpr fun k hk ↦ ?_
  simpa only [coord_apply] using
    (c.mem_dualFace_iff.mp (h (b.coord_mem_dualFace hk))).1 l hl

/-- Inclusion of dual facets already forces the second normal to be a multiple of the first. -/
theorem eq_smul_of_dualFacet_subset (h : b.dualFacet i ⊆ c.dualFacet j) :
    c j = b.repr (c j) i • b i := by
  apply b.eq_smul_of_repr_support_subset_singleton
  intro k hk
  apply Finset.mem_singleton.mpr
  by_contra hki
  have hzero := (c.mem_dualFacet_iff.mp (h (b.coord_mem_dualFacet hki))).1
  exact Finsupp.mem_support_iff.mp hk (by simpa only [coord_apply] using hzero)

end Coord

/-- The asymmetric information used to show that the matches in opposite directions
are inverse. The positive entry in one matrix detects the support in the other. -/
private structure FaceMatch [LT R] (n : s ≃ t) (k : ι) (l : κ) : Prop where
  normal : ∀ hk : k ∈ s, l = n ⟨k, hk⟩
  free : k ∉ s → l ∉ t
  pos : k ∉ s → 0 < c.repr (b k) l
  zero : ∀ m, m ∉ s → m ≠ k → b.repr (c l) m = 0

private theorem FaceMatch.eq [LT R] [Std.Irrefl (α := R) (· < ·)]
    {b : Basis ι R M} {c : Basis κ R M}
    {n : s ≃ t} {k m : ι} {l : κ} (h : b.FaceMatch c n k l) (h' : c.FaceMatch b n.symm l m) :
    m = k := by
  by_cases hk : k ∈ s
  · obtain rfl := h.normal hk
    simpa using h'.normal (n ⟨k, hk⟩).property
  by_contra hmk
  have hp := h'.pos (h.free hk)
  rw [h.zero m (h'.free (h.free hk)) hmk] at hp
  exact irrefl _ hp

variable [PartialOrder R] [IsOrderedRing R] [PosMulStrictMono R] [Nontrivial R]

private theorem exists_index_of_dualFace_eq (h : b.dualFace s = c.dualFace t)
    (n : s ≃ t) (k : ι) : ∃ l, b.FaceMatch c n k l := by
  have hrow (m : ι) (hm : m ∉ s) :
      (∀ l ∈ t, b.repr (c l) m = 0) ∧ ∀ l, 0 ≤ b.repr (c l) m := by
    have hm' := b.coord_mem_dualFace hm
    rw [h, mem_dualFace_iff] at hm'
    simpa only [coord_apply] using hm'
  by_cases hk : k ∈ s
  · exact ⟨n ⟨k, hk⟩, fun _ ↦ rfl, fun hn ↦ (hn hk).elim, fun hn ↦ (hn hk).elim,
      fun m hm _ ↦ (hrow m hm).1 _ (n ⟨k, hk⟩).property⟩
  have hcol (l : κ) (hl : l ∉ t) : 0 ≤ c.repr (b k) l := by
    have hl' := c.coord_mem_dualFace hl
    rw [← h, mem_dualFace_iff] at hl'
    simpa only [coord_apply] using hl'.2 k
  -- Expand the Kronecker delta through the other basis. Only finite supports enter.
  have hsum (m : ι) : ∑ l ∈ (c.repr (b k)).support, c.repr (b k) l * b.repr (c l) m =
      Finsupp.single k 1 m := by
    rw [← b.repr_self]
    conv_rhs => rw [← c.linearCombination_repr (b k), Finsupp.linearCombination_apply,
      Finsupp.sum]
    simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  -- A nonzero summand on the diagonal singles out a match.
  obtain ⟨l, hl, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (ne_of_eq_of_ne ((hsum k).trans Finsupp.single_eq_same) one_ne_zero)
  have hlj : l ∉ t := fun hl ↦ hne (by rw [(hrow k hk).1 _ hl, mul_zero])
  have hpos := (hcol l hlj).lt_of_ne (Finsupp.mem_support_iff.mp hl).symm
  refine ⟨l, fun h ↦ (hk h).elim, fun _ ↦ hlj, fun _ ↦ hpos, ?_⟩
  intro m hm hmk
  -- Off the diagonal all summands are nonnegative and their sum is zero.
  have hzero := (hsum m).trans (Finsupp.single_eq_of_ne hmk)
  have hnn (j : κ) : 0 ≤ c.repr (b k) j * b.repr (c j) m := by
    by_cases hj : j ∈ t
    · simp [(hrow m hm).1 _ hj]
    exact mul_nonneg (hcol j hj) ((hrow m hm).2 j)
  have hz := (Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ hnn t).mp hzero l hl
  by_contra hn
  exact (mul_pos hpos (((hrow m hm).2 l).lt_of_ne (Ne.symm hn))).ne' hz

/-- **Matching across a common face.** Any matching of the vanishing indices extends
to one of all the basis vectors. Outside the vanishing rows the change of basis is
diagonal, with positive diagonal entries. -/
theorem exists_equiv_of_dualFace_eq (h : b.dualFace s = c.dualFace t) (n : s ≃ t) :
    ∃ e : ι ≃ κ, (∀ k : s, e k = n k) ∧ (∀ k ∉ s, 0 < b.repr (c (e k)) k) ∧
      ∀ k m, m ∉ s → m ≠ k → b.repr (c (e k)) m = 0 := by
  choose f hf using b.exists_index_of_dualFace_eq c h n
  choose g hg using c.exists_index_of_dualFace_eq b h.symm n.symm
  have hgf (k : ι) := (hf k).eq (hg (f k))
  have hfg (l : κ) := (hg l).eq (hf (g l))
  refine ⟨⟨f, g, hgf, hfg⟩, fun k ↦ (hf k).normal k.property, fun k hk ↦ ?_, fun k ↦ (hf k).zero⟩
  have hp := (hg (f k)).pos ((hf k).free hk)
  rw [hgf] at hp
  exact hp

/-- **Matching across a common facet.** After matching the normals, the change of basis
is diagonal with positive diagonal entries away from the normal row. In particular,
each remaining vector is a positive multiple of its match modulo the normal. -/
theorem exists_equiv_of_dualFacet_eq (h : b.dualFacet i = c.dualFacet j) :
    ∃ e : ι ≃ κ, e i = j ∧ ∀ k, k ≠ i → 0 < b.repr (c (e k)) k ∧
      c (e k) = b.repr (c (e k)) k • b k + b.repr (c (e k)) i • b i := by
  obtain ⟨e, he, hp, hz⟩ := b.exists_equiv_of_dualFace_eq c
    (s := {i}) (t := {j}) (by simpa using h) (Equiv.ofUnique _ _)
  refine ⟨e, (he ⟨i, rfl⟩).trans (Set.mem_singleton_iff.mp (Subtype.property _)),
    fun k hk ↦ ⟨hp k hk, ?_⟩⟩
  apply b.repr.injective
  ext m
  by_cases hmi : m = i
  · simp [hmi, Ne.symm hk]
  by_cases hmk : m = k
  · simp [hmk, hk]
  simp [hmi, hmk, hz k m hmi hmk]

end Module.Basis

namespace TauCeti

open Module

variable {P K M : Type*} {ι : P → Type*} [Semiring K] [Preorder K] [ZeroLEOneClass K]
  [AddCommMonoid M] [Module K M] (b : ∀ p, Basis (ι p) K M) (cross : ∀ p, ι p → P)
  (hadj : ∀ p i, ∃ j, (b p).dualFacet i ⊆ (b (cross p i)).dualFacet j ∧
    (b p).repr (b (cross p i) j) i < 0)

include hadj

/-- If each facet lies in a facet of the chosen neighbour and the corresponding
normal points to the opposite side, distinct facets lead to distinct neighbours. -/
theorem injective_of_dualFacet_subset (p : P) : Function.Injective (cross p) := by
  intro i k h
  by_contra hne
  obtain ⟨j, _, hj⟩ := hadj p i
  have hk := hadj p k
  rw [← h] at hk
  obtain ⟨l, hl, _⟩ := hk
  -- The coordinate detecting the negative entry across i is nonnegative
  -- on every normal of the neighbour across k.
  have hmem := hl ((b p).coord_mem_dualFacet hne)
  exact hj.not_ge (((b (cross p i)).mem_dualFacet_iff.mp hmem).2 j)

/-- If each facet lies in a facet of an opposite neighbour in a finite family
of chambers, every chamber has finitely many facets. -/
theorem finite_of_dualFacet_subset [Finite P] (p : P) : Finite (ι p) :=
  Finite.of_injective _ (injective_of_dualFacet_subset b cross hadj p)

end TauCeti
