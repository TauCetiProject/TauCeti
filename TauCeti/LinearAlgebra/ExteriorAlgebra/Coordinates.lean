/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Combinatorics.Colex
public import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.Tactic.LinearCombination
import TauCeti.Combinatorics.Colex
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior creation and contraction in the coordinates of an exterior basis

Let `b` be a basis of `M` indexed by a finite linearly ordered type `I`. The exterior algebra
`⋀ M` then has the basis `b.ExteriorAlgebra`, indexed by `Finset I`, whose vector for
`s = {i₁ < ⋯ < iₖ}` is `b i₁ ∧ ⋯ ∧ b iₖ`, so an element of `⋀ M` is the same thing as its
coordinate vector in `Finset I → R`. This file transports the two basic operators on `⋀ M` to
coordinate vectors:

* **creation** `εᵢ`, left exterior multiplication by `b i`
  (`Module.Basis.exteriorCreation`), and
* **contraction** `ιᵢ`, contraction by the coordinate functional `b.coord i`
  (`Module.Basis.exteriorContraction`).

In coordinates `εᵢ` moves the coefficient of `s` to `insert i s` and `ιᵢ` moves the coefficient of
`s` to `s.erase i`, each with the shuffle sign `TauCeti.ExteriorAlgebra.basisEraseSign` that moves
`i` to the front (`Module.Basis.exteriorAlgebra_repr_ι_mul` in `Basis.repr` for arbitrary index
types, and `Module.Basis.exteriorCreation_apply`, `Module.Basis.exteriorContraction_apply` for
finite index types).
So they depend only on the index type of the basis, not on the basis itself
(`Module.Basis.exteriorCreation_eq_exteriorCreation`,
`Module.Basis.exteriorContraction_eq_exteriorContraction`).
The operators satisfy the canonical anticommutation relation `εᵢ ιⱼ + ιⱼ εᵢ = δᵢⱼ`
(`Module.Basis.exteriorCreation_mul_exteriorContraction_add_swap`), creations anticommute among
themselves (`Module.Basis.exteriorCreation_mul_exteriorCreation_add_swap`), so a double sum
`∑ⱼ ∑ᵢ εⱼ εᵢ Xⱼᵢ` with symmetric coefficients vanishes
(`Module.Basis.sum_sum_exteriorCreation_exteriorCreation_eq_zero`), and contractions anticommute
too (`Module.Basis.exteriorContraction_mul_exteriorContraction_add_swap`). The product `εᵢ ιᵢ` is
the occupation projection onto the coordinates `s` containing `i`
(`Module.Basis.exteriorCreation_mul_exteriorContraction_self_apply`), so the commutator
`⁅εᵢ, ιᵢ⁆` multiplies the coefficient of `s` by `1` if `i ∈ s` and by `-1` otherwise
(`Module.Basis.lie_exteriorCreation_exteriorContraction_self_apply`), and `ιᵢ` is the transpose
of `εᵢ` for the standard pairing of coordinate vectors
(`Module.Basis.sum_exteriorCreation_apply_mul`). Hence `|ιᵢ φ|² + |εᵢ φ|² = |φ|²`
(`Module.Basis.sum_exteriorContraction_apply_sq_add_sum_exteriorCreation_apply_sq`), and over an
ordered ring the commutator `⁅εᵢ, ιⱼ⁆` has quadratic form bounded by `|φ|²`
(`Module.Basis.abs_sum_lie_exteriorCreation_exteriorContraction_apply_mul_le`), so a combination
`∑ᵢⱼ Hᵢⱼ ⁅εᵢ, ιⱼ⁆` has quadratic form bounded by `(∑ᵢⱼ |Hᵢⱼ|) |φ|²`
(`Module.Basis.abs_sum_sum_sum_smul_lie_exteriorCreation_exteriorContraction_apply_mul_le`).
Combining the anticommutation relation with these commutators, a double sum of products `εᵢ ιⱼ`
and `ιⱼ εᵢ` reduces to a diagonal term plus commutators
(`TauCeti.sum_creation_contraction_of_anticommutator`).
For an orthonormal basis of a Euclidean space the standard pairing is the induced inner product on
`⋀ M`, so `ιᵢ` is the adjoint of `εᵢ`.

For a basis indexed by any linear order, finite or not, the file also describes left multiplication
by an arbitrary vector in coordinates (`Module.Basis.exteriorAlgebra_repr_ι_mul_eq_sum`), the span
of the exterior basis vectors it involves (`Module.Basis.ι_mul_mem_span_exteriorAlgebra_image`), and
its effect on leading terms for the colexicographic order on index sets
(`Module.Basis.ι_mul_sub_smul_mem_span_exteriorAlgebra_image`). Every nonzero element has a leading
term for this order (`Module.Basis.exists_exteriorAlgebra_repr_ne_zero_and_forall_lt`).
The coordinates of `ι m` are `b.repr m i` at `{i}` and vanish away from degree one
(`Module.Basis.exteriorAlgebra_repr_ι_singleton`,
`Module.Basis.exteriorAlgebra_repr_ι_of_card_ne_one`).
Another linear order on the index type changes the coordinates only by signs
(`Module.Basis.exists_exteriorAlgebra_repr_reindex_eq_smul`).

Coordinate vectors are what one differentiates: a differential form on `ℝⁿ` is a function with
values in the coordinate space `Finset (Fin n) → ℝ`, a finite-dimensional normed space, and the
exterior derivative, its formal adjoint and their deformations are sums of these operators applied
to partial derivatives.

## References

* F. W. Warner, *Foundations of Differentiable Manifolds and Lie Groups*, §6.1.
* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), §2, for the
  creation and annihilation operators on forms.
-/

public section

open CliffordAlgebra TauCeti.ExteriorAlgebra

namespace Module.Basis

section Repr

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I]
  (b : Module.Basis I R M)

/-- Permuting the factors of a product of vectors in the exterior algebra changes it at most by a
sign. -/
theorem _root_.List.Perm.exists_prod_map_exteriorAlgebraι_eq_smul {l l' : List M} (h : l.Perm l') :
    ∃ ε : ℤˣ, (l.map (ExteriorAlgebra.ι R)).prod = ε • (l'.map (ExteriorAlgebra.ι R)).prod := by
  induction h with
  | nil => exact ⟨1, by simp⟩
  | cons m _ ih =>
    obtain ⟨ε, h⟩ := ih
    exact ⟨ε, by simp [h, mul_smul_comm]⟩
  | swap m m' l =>
    refine ⟨-1, ?_⟩
    simp only [List.map_cons, List.prod_cons, ← mul_assoc]
    rw [eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap m' m), Units.neg_smul, one_smul,
      neg_mul]
  | trans _ _ h₁ h₂ =>
    obtain ⟨ε₁, h₁⟩ := h₁
    obtain ⟨ε₂, h₂⟩ := h₂
    exact ⟨ε₁ * ε₂, by rw [h₁, h₂, mul_smul]⟩

/-- **Reindexing changes the exterior coordinates only by signs**, which do not depend on the
element: the two linear orders need not correspond to each other. In particular, the coordinates for
two linear orders on one index type agree up to signs. -/
theorem exists_exteriorAlgebra_repr_reindex_eq_smul {J : Type*} [LinearOrder J] (e : I ≃ J)
    (s : Finset I) : ∃ ε : ℤˣ, ∀ x, (b.reindex e).ExteriorAlgebra.repr x (s.map e.toEmbedding) =
      ε • b.ExteriorAlgebra.repr x s := by
  have h (t : Finset I) : ∃ ε : ℤˣ, b.ExteriorAlgebra t =
      ε • (b.reindex e).ExteriorAlgebra (t.map e.toEmbedding) := by
    rw [b.exteriorAlgebra_eq_prod_map_sort, (b.reindex e).exteriorAlgebra_eq_prod_map_sort]
    refine List.Perm.exists_prod_map_exteriorAlgebraι_eq_smul ?_
    have hp : t.sort.Perm ((t.map e.toEmbedding).sort.map e.symm) :=
      (List.perm_ext_iff_of_nodup (t.sort_nodup _)
        ((Finset.sort_nodup _ _).map e.symm.injective)).2 fun i ↦ by
          simp [Equiv.symm_apply_eq]
    simpa [Function.comp_def] using hp.map b
  choose ε hε using h
  refine ⟨ε s, fun x ↦ ?_⟩
  suffices h : (b.reindex e).ExteriorAlgebra.coord (s.map e.toEmbedding) =
      (ε s : ℤ) • b.ExteriorAlgebra.coord s by
    simpa [Units.smul_def] using congr($h x)
  refine b.ExteriorAlgebra.ext fun t ↦ ?_
  rw [LinearMap.smul_apply, coord_apply, coord_apply, repr_self, hε, Units.smul_def, map_zsmul,
    repr_self]
  rcases eq_or_ne t s with rfl | hst
  · simp
  · rw [_root_.smul_apply, Finsupp.single_eq_of_ne' hst,
      Finsupp.single_eq_of_ne' ((Finset.map_injective _).ne hst), smul_zero, smul_zero]

/-- **The coordinates of an exterior creation in `Basis.repr`**: the `s`-coordinate of
`ι (b i) * x` in `b.ExteriorAlgebra` is `basisEraseSign i s • repr x (s.erase i)` when
`i ∈ s`, and `0` otherwise. -/
theorem exteriorAlgebra_repr_ι_mul (i : I) (x : _root_.ExteriorAlgebra R M) (s : Finset I) :
    b.ExteriorAlgebra.repr (_root_.ExteriorAlgebra.ι R (b i) * x) s =
      if i ∈ s then basisEraseSign i s • b.ExteriorAlgebra.repr x (s.erase i) else 0 := by
  classical
  conv_lhs =>
    rw [← b.ExteriorAlgebra.linearCombination_repr x, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.mul_sum]
  simp only [Algebra.mul_smul_comm, map_sum, map_smul, TauCeti.ExteriorAlgebra.ι_mul_basis,
    apply_ite, map_zero, map_zsmul_unit, Basis.repr_self, _root_.sum_apply,
    FunLike.coe_smul, smul_zero]
  split_ifs with hi
  · rw [Finset.sum_eq_single (s.erase i)]
    · simp [Finset.insert_erase hi]
    · intro t _ hts
      split_ifs with hit
      · rfl
      · have : insert i t ≠ s := fun h ↦ hts (by rw [← h, Finset.erase_insert hit])
        simp [this]
    · intro hmem
      simp [Finsupp.notMem_support_iff.mp hmem]
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with hit
    · rfl
    · have : insert i t ≠ s := fun h ↦ hi (h ▸ Finset.mem_insert_self i t)
      simp [this]

/-- **The coordinates of a left exterior multiplication**: the `s`-coordinate of `ι m * x` in
`b.ExteriorAlgebra` is the Laplace expansion `∑_{i ∈ s} ± mᵢ x_{s ∖ i}`. -/
theorem exteriorAlgebra_repr_ι_mul_eq_sum (m : M) (x : _root_.ExteriorAlgebra R M) (s : Finset I) :
    b.ExteriorAlgebra.repr (_root_.ExteriorAlgebra.ι R m * x) s =
      ∑ i ∈ s, basisEraseSign i s • (b.repr m i * b.ExteriorAlgebra.repr x (s.erase i)) := by
  classical
  rw [← b.linearCombination_repr m]
  generalize b.repr m = c
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' hc hc' =>
    simp only [map_add, add_mul, add_apply, hc, hc', smul_add, Finset.sum_add_distrib]
  | single i r =>
    simp [exteriorAlgebra_repr_ι_mul, Finsupp.single_apply, mul_smul_comm]

/-- The coordinate of a degree-one element `ι m` at the singleton `{i}` is the `i`-th coordinate
of `m`. -/
@[simp]
theorem exteriorAlgebra_repr_ι_singleton (m : M) (i : I) :
    b.ExteriorAlgebra.repr (_root_.ExteriorAlgebra.ι R m) {i} = b.repr m i := by
  have h1 : b.ExteriorAlgebra ∅ = 1 := by simp [_root_.ExteriorAlgebra.basis_apply]
  have h := b.exteriorAlgebra_repr_ι_mul_eq_sum m 1 {i}
  rw [mul_one, Finset.sum_singleton, Finset.erase_singleton, ← h1] at h
  simpa [Finset.filter_singleton] using h

/-- The coordinate of a degree-one element `ι m` at any finite set `s` of cardinality different
from `1` vanishes. -/
@[simp]
theorem exteriorAlgebra_repr_ι_of_card_ne_one (m : M) {s : Finset I} (hs : s.card ≠ 1) :
    b.ExteriorAlgebra.repr (_root_.ExteriorAlgebra.ι R m) s = 0 :=
  b.exteriorAlgebra_repr_coe_of_card_ne ⟨_, ι_mem_exteriorPower_one m⟩ hs

/-- **Products of vectors and exterior basis vectors.** If `m` is a combination of the basis vectors
`b i` with `i ∈ J`, and `x` is a combination of the exterior basis vectors indexed by `T`, then
`m ∧ x` is a combination of the exterior basis vectors indexed by the sets `insert i t` with
`i ∈ J`, `t ∈ T` and `i ∉ t`. -/
theorem ι_mul_mem_span_exteriorAlgebra_image {J : Set I} {T U : Set (Finset I)}
    (h : ∀ i ∈ J, ∀ t ∈ T, i ∉ t → insert i t ∈ U) {m : M} (hm : m ∈ Submodule.span R (b '' J))
    {x : _root_.ExteriorAlgebra R M} (hx : x ∈ Submodule.span R (b.ExteriorAlgebra '' T)) :
    _root_.ExteriorAlgebra.ι R m * x ∈ Submodule.span R (b.ExteriorAlgebra '' U) := by
  have hle : (Submodule.span R (b '' J)).map (_root_.ExteriorAlgebra.ι R) *
      Submodule.span R (b.ExteriorAlgebra '' T) ≤ Submodule.span R (b.ExteriorAlgebra '' U) := by
    rw [Submodule.map_span, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨_, ⟨i, hi, rfl⟩, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    simp only [TauCeti.ExteriorAlgebra.ι_mul_basis]
    split_ifs with hit
    · exact zero_mem _
    · rw [Units.smul_def]
      exact zsmul_mem (Submodule.subset_span (Set.mem_image_of_mem _ (h i hi t ht hit))) _
  exact hle (Submodule.mul_mem_mul (Submodule.mem_map_of_mem hm) hx)

/-- **Leading terms of exterior products.** Order the exterior basis vectors by the colexicographic
order on their indices. If `m` has leading term `c • b i` and `x` has leading term
`d • b.ExteriorAlgebra s`, where `i ∉ s`, then `m ∧ x` has leading term
`± (c * d) • b.ExteriorAlgebra (insert i s)`. -/
theorem ι_mul_sub_smul_mem_span_exteriorAlgebra_image {s : Finset I} {i : I} (hi : i ∉ s)
    {m : M} {c d : R} (hm : m - c • b i ∈ Submodule.span R (b '' Set.Iio i))
    {x : _root_.ExteriorAlgebra R M} (hx : x - d • b.ExteriorAlgebra s ∈
      Submodule.span R (b.ExteriorAlgebra '' {t | toColex t < toColex s})) :
    _root_.ExteriorAlgebra.ι R m * x -
        (c * d) • basisEraseSign i (insert i s) • b.ExteriorAlgebra (insert i s) ∈
      Submodule.span R (b.ExteriorAlgebra '' {t | toColex t < toColex (insert i s)}) := by
  have hxs : x ∈ Submodule.span R (b.ExteriorAlgebra '' {t | toColex t ≤ toColex s}) := by
    rw [← sub_add_cancel x (d • b.ExteriorAlgebra s)]
    exact add_mem (Submodule.span_mono (Set.image_mono fun t ht ↦
        (le_of_lt ht : toColex t ≤ toColex s)) hx)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, le_refl (toColex s), rfl⟩))
  have h₁ := b.ι_mul_mem_span_exteriorAlgebra_image
    (U := {t | toColex t < toColex (insert i s)})
    (fun j hj t ht _ ↦ Finset.Colex.toColex_insert_lt_toColex_insert_of_lt hj hi ht) hm hxs
  have h₂ := b.ι_mul_mem_span_exteriorAlgebra_image (J := {i})
    (U := {t | toColex t < toColex (insert i s)})
    (by rintro _ rfl t ht -; exact Finset.Colex.toColex_insert_lt_toColex_insert hi ht)
    (Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_image_of_mem b rfl))) hx
  convert add_mem h₁ h₂ using 1
  have hlead : _root_.ExteriorAlgebra.ι R (c • b i) * d • b.ExteriorAlgebra s =
      (c * d) • basisEraseSign i (insert i s) • b.ExteriorAlgebra (insert i s) := by
    simp [TauCeti.ExteriorAlgebra.ι_mul_basis, hi, smul_smul, mul_comm]
  rw [← hlead, map_sub, sub_mul, mul_sub, sub_add_sub_cancel]

/-- **Existence of leading terms.** A nonzero element of the exterior algebra has a largest index,
for the colexicographic order, at which its coordinate in `b.ExteriorAlgebra` is nonzero. -/
theorem exists_exteriorAlgebra_repr_ne_zero_and_forall_lt {x : _root_.ExteriorAlgebra R M}
    (hx : x ≠ 0) : ∃ s, b.ExteriorAlgebra.repr x s ≠ 0 ∧
      ∀ t, toColex s < toColex t → b.ExteriorAlgebra.repr x t = 0 := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image (b.ExteriorAlgebra.repr x).support toColex
    (Finsupp.support_nonempty_iff.2 (b.ExteriorAlgebra.repr.map_ne_zero_iff.2 hx))
  exact ⟨s, Finsupp.mem_support_iff.1 hs, fun t ht ↦
    Finsupp.notMem_support_iff.1 fun h ↦ (hmax t h).not_gt ht⟩

end Repr

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] [LinearOrder I] [Fintype I]
  (b : Module.Basis I R M)

/-- **Exterior creation in coordinates**: left exterior multiplication by `b i` on `⋀ M`, written in
the coordinates of the exterior basis `b.ExteriorAlgebra`. -/
noncomputable def exteriorCreation (i : I) : Module.End R (Finset I → R) :=
  b.ExteriorAlgebra.equivFun.conj (LinearMap.mulLeft R (ExteriorAlgebra.ι R (b i)))

/-- **Exterior contraction in coordinates**: contraction by the coordinate functional `b.coord i`
on `⋀ M`, written in the coordinates of the exterior basis `b.ExteriorAlgebra`. -/
noncomputable def exteriorContraction (i : I) : Module.End R (Finset I → R) :=
  b.ExteriorAlgebra.equivFun.conj (contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i))

/-- Exterior creation in coordinates is conjugate to left multiplication by `b i`. -/
theorem exteriorCreation_equivFun (i : I) (x : _root_.ExteriorAlgebra R M) :
    b.exteriorCreation i (b.ExteriorAlgebra.equivFun x) =
      b.ExteriorAlgebra.equivFun (ExteriorAlgebra.ι R (b i) * x) := by
  simp [exteriorCreation, LinearEquiv.conj_apply]

/-- Exterior contraction in coordinates is conjugate to contraction by `b.coord i`. -/
theorem exteriorContraction_equivFun (i : I) (x : _root_.ExteriorAlgebra R M) :
    b.exteriorContraction i (b.ExteriorAlgebra.equivFun x) =
      b.ExteriorAlgebra.equivFun (contractLeft (Q := (0 : QuadraticForm R M)) (b.coord i) x) := by
  simp [exteriorContraction, LinearEquiv.conj_apply]

/-- **The coordinates of an exterior creation**: the coefficient of `s` in `εᵢ φ` is the coefficient
of `s.erase i` in `φ`, with the sign that moves `i` to the front of `s`, when `i ∈ s`, and zero
otherwise. -/
@[simp]
theorem exteriorCreation_apply (i : I) (φ : Finset I → R) (s : Finset I) :
    b.exteriorCreation i φ s = if i ∈ s then basisEraseSign i s • φ (s.erase i) else 0 := by
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  rw [exteriorCreation_equivFun, Basis.equivFun_apply]
  exact b.exteriorAlgebra_repr_ι_mul i x s

/-- **The coordinates of an exterior contraction**: the coefficient of `s` in `ιᵢ φ` is the
coefficient of `insert i s` in `φ`, with the sign that moves `i` to the front of `insert i s`, when
`i ∉ s`, and zero otherwise. -/
@[simp]
theorem exteriorContraction_apply (i : I) (φ : Finset I → R) (s : Finset I) :
    b.exteriorContraction i φ s =
      if i ∈ s then 0 else basisEraseSign i (insert i s) • φ (insert i s) := by
  classical
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  rw [exteriorContraction_equivFun, ← b.ExteriorAlgebra.sum_repr x]
  simp only [map_sum, map_smul, TauCeti.ExteriorAlgebra.contractLeft_coord_basis,
    apply_ite, map_zero, map_zsmul_unit, Basis.equivFun_apply, Basis.repr_self, Finset.sum_apply,
    Pi.smul_apply, smul_zero, Finsupp.single_apply]
  split_ifs with hi
  · refine Finset.sum_eq_zero fun t _ ↦ ?_
    split_ifs with hit
    · have : t.erase i ≠ s := fun h ↦ Finset.notMem_erase i t (h ▸ hi)
      simp [this]
    · rfl
  · rw [Finset.sum_eq_single (insert i s)]
    · simp [Finset.erase_insert hi]
    · intro t _ hts
      split_ifs with hit
      · have : t.erase i ≠ s := fun h ↦ hts (by rw [← h, Finset.insert_erase hit])
        simp [this]
      · rfl
    · simp

/-- **Exterior creation in coordinates does not depend on the basis**: it only moves coefficients
between index sets, with shuffle signs (`Module.Basis.exteriorCreation_apply`). -/
theorem exteriorCreation_eq_exteriorCreation {M' : Type*} [AddCommGroup M'] [Module R M']
    (b' : Module.Basis I R M') (i : I) : b.exteriorCreation i = b'.exteriorCreation i :=
  LinearMap.ext fun φ ↦ funext fun s ↦ by simp only [exteriorCreation_apply]

/-- **Exterior contraction in coordinates does not depend on the basis**: it only moves
coefficients between index sets, with shuffle signs (`Module.Basis.exteriorContraction_apply`). -/
theorem exteriorContraction_eq_exteriorContraction {M' : Type*} [AddCommGroup M'] [Module R M']
    (b' : Module.Basis I R M') (i : I) : b.exteriorContraction i = b'.exteriorContraction i :=
  LinearMap.ext fun φ ↦ funext fun s ↦ by simp only [exteriorContraction_apply]

/-- **The canonical anticommutation relation**: `εᵢ ιⱼ + ιⱼ εᵢ` is the identity when `i = j` and
zero otherwise. -/
theorem exteriorCreation_mul_exteriorContraction_add_swap (i j : I) :
    b.exteriorCreation i * b.exteriorContraction j +
        b.exteriorContraction j * b.exteriorCreation i =
      if i = j then 1 else 0 := by
  classical
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  simp only [LinearMap.add_apply, mul_apply_eq_comp, exteriorContraction_equivFun,
    exteriorCreation_equivFun, contractLeft_ι_mul, ← map_add, add_sub_cancel,
    Basis.coord_apply, Basis.repr_self, Finsupp.single_apply, @eq_comm _ j]
  split_ifs with h
  · subst h
    simp
  · simp

/-- **Exterior creations anticommute**: `εᵢ εⱼ + εⱼ εᵢ = 0`. -/
theorem exteriorCreation_mul_exteriorCreation_add_swap (i j : I) :
    b.exteriorCreation i * b.exteriorCreation j + b.exteriorCreation j * b.exteriorCreation i =
      0 := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  simp only [LinearMap.add_apply, mul_apply_eq_comp, exteriorCreation_equivFun, ← map_add,
    ← mul_assoc, ← add_mul, ExteriorAlgebra.ι_add_mul_swap, zero_mul, map_zero,
    LinearMap.zero_apply]

/-- A double sum `∑ⱼ ∑ᵢ εⱼ εᵢ Xⱼᵢ` with symmetric coefficients vanishes, since creations
anticommute and square to zero. -/
theorem sum_sum_exteriorCreation_exteriorCreation_eq_zero (X : I → I → Finset I → R)
    (hX : ∀ i j, X i j = X j i) :
    ∑ j, ∑ i, b.exteriorCreation j (b.exteriorCreation i (X j i)) = 0 := by
  rw [← Fintype.sum_prod_type']
  refine Finset.sum_involution (fun p _ ↦ p.swap) (fun ⟨j, i⟩ _ ↦ ?_)
    (fun ⟨j, i⟩ _ h hp ↦ h ?_) (fun p _ ↦ Finset.mem_univ _) (fun p _ ↦ p.swap_swap)
  · rw [Prod.swap_prod_mk, hX i j]
    exact congr($(b.exteriorCreation_mul_exteriorCreation_add_swap j i) (X j i))
  · obtain rfl : i = j := congrArg Prod.fst hp
    obtain ⟨x, hx⟩ := b.ExteriorAlgebra.equivFun.surjective (X i i)
    rw [← hx, exteriorCreation_equivFun, exteriorCreation_equivFun, ← mul_assoc,
      ExteriorAlgebra.ι_sq_zero, zero_mul, map_zero]

/-- **Exterior contractions anticommute**: `ιᵢ ιⱼ + ιⱼ ιᵢ = 0`. -/
theorem exteriorContraction_mul_exteriorContraction_add_swap (i j : I) :
    b.exteriorContraction i * b.exteriorContraction j +
        b.exteriorContraction j * b.exteriorContraction i =
      0 := by
  refine LinearMap.ext fun φ ↦ ?_
  obtain ⟨x, rfl⟩ := b.ExteriorAlgebra.equivFun.surjective φ
  simp only [LinearMap.add_apply, mul_apply_eq_comp, exteriorContraction_equivFun, ← map_add,
    contractLeft_comm (b.coord i) (b.coord j), neg_add_cancel, map_zero, LinearMap.zero_apply]

/-- **The occupation projection**: `εᵢ ιᵢ` keeps the coefficients of the index sets containing `i`
and kills the others. -/
theorem exteriorCreation_mul_exteriorContraction_self_apply (i : I) (φ : Finset I → R)
    (s : Finset I) :
    (b.exteriorCreation i * b.exteriorContraction i) φ s = if i ∈ s then φ s else 0 := by
  classical
  rw [mul_apply_eq_comp, exteriorCreation_apply]
  split_ifs with hi
  · rw [exteriorContraction_apply, ite_eq_right (Finset.notMem_erase i s), Finset.insert_erase hi,
      smul_smul, ← sq, Int.units_sq, one_smul]
  · rfl

/-- **The commutator `⁅εᵢ, ιᵢ⁆`** multiplies the coefficient of an index set by `1` if it contains
`i` and by `-1` otherwise. -/
theorem lie_exteriorCreation_exteriorContraction_self_apply (i : I) (φ : Finset I → R)
    (s : Finset I) :
    ⁅b.exteriorCreation i, b.exteriorContraction i⁆ φ s = if i ∈ s then φ s else -φ s := by
  have h := congr($(b.exteriorCreation_mul_exteriorContraction_add_swap i i) φ s)
  simp only [LinearMap.add_apply, Pi.add_apply, ↓reduceIte, one_apply_eq_self] at h
  rw [Ring.lie_def, LinearMap.sub_apply, Pi.sub_apply]
  have hp := b.exteriorCreation_mul_exteriorContraction_self_apply i φ s
  split_ifs at hp ⊢ <;> linear_combination 2 * hp - h

/-- `ιᵢ` is the transpose of `εᵢ` for the standard pairing `∑ s, φ s * ψ s` of coordinate
vectors. -/
theorem sum_exteriorCreation_apply_mul (i : I) (φ ψ : Finset I → R) :
    ∑ s, b.exteriorCreation i φ s * ψ s = ∑ s, φ s * b.exteriorContraction i ψ s := by
  classical
  simp only [exteriorCreation_apply, exteriorContraction_apply, ite_mul, zero_mul, mul_ite,
    mul_zero]
  rw [← Finset.sum_filter]
  simp only [← ite_not _ _ (0 : R)]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun s ↦ s.erase i) (fun s ↦ insert i s) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.insert_erase hs
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    exact Finset.erase_insert hs
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
    rw [Finset.insert_erase hs, Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul]
    ring

/-- **Creation and contraction split the squared norm.** For the standard pairing of coordinate
vectors, `|ιᵢ φ|² + |εᵢ φ|² = |φ|²`: this is the canonical anticommutation relation
`εᵢ ιᵢ + ιᵢ εᵢ = 1` paired with `φ`, since `ιᵢ` is the transpose of `εᵢ`. -/
theorem sum_exteriorContraction_apply_sq_add_sum_exteriorCreation_apply_sq (i : I)
    (φ : Finset I → R) :
    ∑ s, b.exteriorContraction i φ s ^ 2 + ∑ s, b.exteriorCreation i φ s ^ 2 = ∑ s, φ s ^ 2 := by
  have h := congr($(b.exteriorCreation_mul_exteriorContraction_add_swap i i) φ)
  simp only [LinearMap.add_apply, mul_apply_eq_comp, ↓reduceIte, one_apply_eq_self] at h
  have h₁ : ∑ s, b.exteriorContraction i φ s ^ 2 =
      ∑ s, b.exteriorCreation i (b.exteriorContraction i φ) s * φ s := by
    simp only [sq, b.sum_exteriorCreation_apply_mul]
  have h₂ : ∑ s, b.exteriorCreation i φ s ^ 2 =
      ∑ s, b.exteriorContraction i (b.exteriorCreation i φ) s * φ s := by
    simp only [sq, b.sum_exteriorCreation_apply_mul, mul_comm]
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [← add_mul, ← Pi.add_apply, h, sq]

/-- **The quadratic form of the commutator `⁅εᵢ, ιⱼ⁆` is bounded by the squared norm.** For
coordinates in an ordered ring, `|⟨⁅εᵢ, ιⱼ⁆ φ, φ⟩| ≤ |φ|²` for the standard pairing. Indeed
`⟨⁅εᵢ, ιⱼ⁆ φ, φ⟩ = ⟨ιⱼ φ, ιᵢ φ⟩ - ⟨εⱼ φ, εᵢ φ⟩`, and `|ιₖ φ|² + |εₖ φ|² = |φ|²` for `k = i, j`.
This bounds the quadratic form only: for `i ≠ j` the operator `⁅εᵢ, ιⱼ⁆ = 2 εᵢ ιⱼ` is not a
contraction. -/
theorem abs_sum_lie_exteriorCreation_exteriorContraction_apply_mul_le [LinearOrder R]
    [IsStrictOrderedRing R] (i j : I) (φ : Finset I → R) :
    |∑ s, ⁅b.exteriorCreation i, b.exteriorContraction j⁆ φ s * φ s| ≤ ∑ s, φ s ^ 2 := by
  have hj := b.sum_exteriorContraction_apply_sq_add_sum_exteriorCreation_apply_sq j φ
  have hi := b.sum_exteriorContraction_apply_sq_add_sum_exteriorCreation_apply_sq i φ
  set a := b.exteriorContraction j φ
  set c := b.exteriorContraction i φ
  set d := b.exteriorCreation j φ
  set e := b.exteriorCreation i φ
  have key : ∑ s, ⁅b.exteriorCreation i, b.exteriorContraction j⁆ φ s * φ s =
      ∑ s, (a s * c s - d s * e s) := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, Pi.sub_apply, sub_mul,
      Finset.sum_sub_distrib, b.sum_exteriorCreation_apply_mul]
    congr 1
    rw [Finset.sum_congr rfl fun s _ ↦ mul_comm _ _, ← b.sum_exteriorCreation_apply_mul]
  have hup : ∑ s, 2 * (a s * c s - d s * e s) ≤ ∑ s, (a s ^ 2 + d s ^ 2 + (c s ^ 2 + e s ^ 2)) :=
    Finset.sum_le_sum fun s _ ↦ by nlinarith [sq_nonneg (a s - c s), sq_nonneg (d s + e s)]
  have hlow : -∑ s, (a s ^ 2 + d s ^ 2 + (c s ^ 2 + e s ^ 2)) ≤
      ∑ s, 2 * (a s * c s - d s * e s) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun s _ ↦ by nlinarith [sq_nonneg (a s + c s), sq_nonneg (d s - e s)]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, hi, hj] at hup hlow
  rw [key, abs_le]
  constructor <;> linarith

/-- **The quadratic form of a weighted sum of commutators `⁅εᵢ, ιⱼ⁆` is bounded by the
weights.** For coordinates in an ordered ring and any coefficients `Hᵢⱼ`,
`|⟨∑ᵢⱼ Hᵢⱼ ⁅εᵢ, ιⱼ⁆ φ, φ⟩| ≤ (∑ᵢⱼ |Hᵢⱼ|) |φ|²`, by the triangle inequality and the bound for the
quadratic form of a single commutator. -/
theorem abs_sum_sum_sum_smul_lie_exteriorCreation_exteriorContraction_apply_mul_le
    [LinearOrder R] [IsStrictOrderedRing R] (H : I → I → R) (φ : Finset I → R) :
    |∑ s, (∑ i, ∑ j, H i j • ⁅b.exteriorCreation i, b.exteriorContraction j⁆ φ) s * φ s| ≤
      (∑ i, ∑ j, |H i j|) * ∑ s, φ s ^ 2 := by
  have h : ∑ s, (∑ i, ∑ j, H i j • ⁅b.exteriorCreation i, b.exteriorContraction j⁆ φ) s * φ s =
      ∑ i, ∑ j, H i j * ∑ s, ⁅b.exteriorCreation i, b.exteriorContraction j⁆ φ s * φ s := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum,
      mul_assoc]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
  rw [h, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left
    (b.abs_sum_lie_exteriorCreation_exteriorContraction_apply_mul_le i j φ) (abs_nonneg _)

end Module.Basis

namespace TauCeti

variable {R V I : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype I] [DecidableEq I]

/-- **A frame identity for creation and contraction operators.** For families `εᵢ`, `ιⱼ` of
operators satisfying the canonical anticommutation relation `εᵢ ιⱼ + ιⱼ εᵢ = δᵢⱼ`, such as
`Module.Basis.exteriorCreation` and `Module.Basis.exteriorContraction`, the double sum of
`εᵢ ιⱼ (Zᵢⱼ + Wᵢⱼ) + ιⱼ εᵢ (Zᵢⱼ - Wᵢⱼ)` is the diagonal `∑ᵢ Zᵢᵢ` plus the commutators
`⁅εᵢ, ιⱼ⁆` applied to `Wᵢⱼ`. -/
theorem sum_creation_contraction_of_anticommutator (ε κ : I → Module.End R V)
    (hcar : ∀ i j, ε i * κ j + κ j * ε i = if i = j then 1 else 0) (Z W : I → I → V) :
    ∑ i, ∑ j, ε i (κ j (Z i j + W i j)) + ∑ i, ∑ j, κ j (ε i (Z i j - W i j)) =
      ∑ i, Z i i + ∑ i, ∑ j, ⁅ε i, κ j⁆ (W i j) := by
  have key : ∀ i j, ε i (κ j (Z i j + W i j)) + κ j (ε i (Z i j - W i j)) =
      (if i = j then Z i j else 0) + ⁅ε i, κ j⁆ (W i j) := by
    intro i j
    have h := congr($(hcar i j) (Z i j))
    simp only [LinearMap.add_apply, mul_apply_eq_comp] at h
    simp only [map_add, map_sub, Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp]
    have h' : (if i = j then Z i j else 0) = ε i (κ j (Z i j)) + κ j (ε i (Z i j)) := by
      rw [h]
      split_ifs <;> simp
    rw [h']
    abel
  rw [← Finset.sum_add_distrib]
  simp_rw [← Finset.sum_add_distrib, key, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

end TauCeti
