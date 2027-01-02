/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Pi
import Mathlib.LinearAlgebra.StdBasis

/-!
# Basic lemmas about bases

A vector whose coordinates in a basis vanish outside a single index is that one coordinate times
the corresponding basis vector. This repackages `Module.Basis.repr_symm_single`, which it runs
through in the same direction, for the common situation where what one holds is a bound on the
support rather than an explicit `Finsupp.single`.

The coordinate and linear-map lemmas hold over a semiring of scalars. For a finite integer basis of
an additive group, we also express an additive map in coordinates. An integer basis, finite or
not, generates the additive group. So an additive map preserving one cannot vanish on an integer
basis if `1 ≠ 0` in the target. Over a ring in which `2 ≠ 0`, no basis vector is the negative of a
basis vector. For a basis indexed by a sum `ι ⊕ κ`, the linear maps with prescribed values on the
vectors indexed by `κ` are parametrized by their values on the vectors indexed by `ι`.

## Main results

* `Module.Basis.exists_apply_eq_of_ne_zero`: over a division ring, every nonzero vector belongs
  to a basis.
* `Module.Basis.eq_smul_of_repr_support_subset_singleton`: a vector supported on one coordinate is
  that coordinate times the corresponding basis vector.
* `Module.Basis.eq_zero_of_linearCombination_inl_eq_inr`: a common linear combination of
  the two disjoint blocks of a sum-indexed basis has both coefficient families zero.
* `Module.Basis.mem_span_image_iff_repr_eq_zero`: a vector lies in the span of the basis vectors
  indexed by `s` exactly when its coordinates outside `s` vanish.
* `Module.Basis.map_span_image_le_iff`: the same criterion for the image of the span of a family
  under a linear map.
* `Module.Basis.repr_map_eq_of_map_basis`: a linear map carrying one basis to another preserves
  coordinates.
* `Module.Basis.repr_apply_eq_sum`: expanding a vector in a finite basis `c` and reading a
  coordinate of its image under a linear map `g` in a basis `b`, in the multiplication order valid
  over a noncommutative semiring.
* `Module.Basis.sum_repr_mul_repr'`: expanding a vector in a finite basis `b'` and reading a
  coordinate in a basis `b`, in the multiplication order valid over a noncommutative semiring.
* `Module.Basis.repr_finsetSum_smul_self_apply`: the `i`-th coordinate of `∑ j ∈ S, f j • b j`
  is `f i` if `i ∈ S` or `f i = 0`.
* `Module.Basis.repr_sum_nsmul_self_apply`: the coordinates of `∑ j, m j • b j` for natural `m j`
  are the `m j`.
* `Module.Basis.sum_smul_eq_sum_repr`: expanding a `Finset` linear combination `∑ j ∈ s, c j • u j`
  in a finite basis `b`.
* `Module.Basis.repr_sum_smul_apply_of_injOn` and
  `Module.Basis.repr_sum_smul_apply_eq_zero_of_notMem_image`: the coordinates of
  `∑ j ∈ s, w j • b (f j)` are the `w j` at the indices `f j` with `j ∈ s` if `f` is injective on
  `s`, and vanish outside the image of `s`.
* `Module.Basis.map_sum_smul`: over a commutative semiring, expanding the image of a finite
  linear combination with the factors in matrix-vector product order.
* `Module.Basis.comp_apply_eq_of_apply`: two compositions of linear maps agreeing on a basis agree
  everywhere.
* `Module.Basis.coord_map_apply`: the coordinates with respect to a basis transported along a
  linear equivalence are the coordinates of the vector transported back.
* `Module.Basis.repr_equiv_apply`: the coordinates in a basis `b'` of the image of a vector under
  `b.equiv b' e` are its coordinates in `b` reindexed along `e`.
* `Module.Basis.coord_bijective_of_subsingleton`: for a basis indexed by a subsingleton type, the
  coordinate along any basis vector is bijective.
* `Module.Basis.coord_singleton`: the coordinate functional of the singleton basis `1` of the
  scalars is the identity.
* `Module.Basis.reindex_reindex`: reindexing a basis twice is reindexing it along the composite
  bijection.
* `Module.Basis.coord_reindex`: the coordinate functionals of a reindexed basis.
* `Module.Basis.linearIndependent_of_repr_eq_single`: a family whose `k`-th member has the
  Kronecker-delta coordinates at indices `j l` is linearly independent.
* `Module.Basis.sum_repr_smul_eq_of_forall_notMem`: let `b` be a basis indexed by `s` and `t` a
  finset containing the basis index `k`. If `u` agrees with `b` on `s ∩ t` and `θ` vanishes on
  `t` outside `s`, then `∑ j ∈ t, b.repr (u j) k • θ j = θ k`.
* `Module.Basis.linearIndependent_coe_basis`: the vectors of a basis of a submodule `U`, viewed in
  the ambient module, are linearly independent.
* `Module.Basis.span_range_coe`: the vectors of a basis of a submodule `U`, viewed in the ambient
  module, span `U`.
* `Module.Basis.span_range_map_coe`: under a semilinear map `f` with surjective scalar
  homomorphism, the images of the basis vectors of `U` span `U.map f`.
* `Module.Basis.linearIndependent_map_coe_basis`: if a semilinear map `f` with surjective scalar
  homomorphism is injective on `U`, the images of the basis vectors of `U` are linearly
  independent over the target semiring.
* `Module.Basis.range_eq_span_comp`: the range of a semilinear map with surjective ring
  homomorphism is spanned by its values on a basis.
* `Module.Basis.ofSpanEq`: a linearly independent family spanning a submodule `U` is a basis of `U`.
* `Module.Basis.eq_sum_repr_smul_of_mem`: an ambient vector in a submodule `U` expands as the
  coordinate sum of any finite basis of `U`.
* `Module.Basis.mem_iff_forall_repr_inr_eq_zero`: if the basis vectors at the indices `Sum.inl i`
  form a basis of a submodule `U`, a vector lies in `U` exactly when its coordinates at the indices
  `Sum.inr j` vanish.
* `Module.Basis.apply_eq_sum_repr_zsmul`: an additive map evaluated at a vector is the sum of its
  values on a finite integer basis, weighted by the coordinates.
* `Module.Basis.addSubgroupClosure_range_eq_top`: a `ℤ`-basis of an abelian group generates it
  as an additive group.
* `Module.Basis.subgroupClosure_range_toMul_eq_top`: a `ℤ`-basis of `Additive G`, for a commutative
  group `G`, generates `G`.
* `Module.Basis.addMonoidHom_comp_ne_zero`: an additive map preserving one takes a nonzero value
  on some integer basis vector if `1 ≠ 0` in the target.
* `Module.Basis.ne_neg`: over a ring in which `2 ≠ 0`, no basis vector is the negative of a basis
  vector.
* `Module.Basis.repr_eq_sub_mul_invOf_mul`: recovering the coordinates of a vector in a basis `e`
  from the coordinates of its image under a linear map `f` in a basis `b`, when `f (e l)` equals
  `b (j l)` up to a multiple of a vector `v` with an invertible coordinate at a pivot index `k₀`.
* `Module.Basis.constrSumInrEquiv`: the linear maps with prescribed values on the basis vectors
  `b (inr j)` correspond to their values on the basis vectors `b (inl l)`.
* `Module.Basis.map_sum_mul_eq_map_mul_apply`: pushing a scaled finite-basis expansion of an
  algebra element through a nonunital ring homomorphism `f` when the scaled coordinates
  and the basis vectors lift through a nonunital ring homomorphism `g`.
* `Module.Basis.algebraMap_mul_constr_eq_algebraMap_sum`: a coordinate-clearing identity for
  evaluating `b.constr S (algebraMap T F ∘ g)` over an algebra `F` of a commutative semiring `T`.
* `Module.Basis.repr_mul_algebraMap`: the coordinates of `x * algebraMap R A r` in a basis of an
  `R`-algebra `A` are `r` times those of `x`.
-/

public section

namespace Module.Basis

section DivisionRing

/-- Every nonzero vector in a vector space over a division ring is a member of some basis. -/
theorem exists_apply_eq_of_ne_zero {K : Type*} {V : Type u} [DivisionRing K] [AddCommMonoid V]
    [Module K V] {v : V} (hv : v ≠ 0) : ∃ (ι : Type u) (b : Basis ι K V) (i : ι), b i = v := by
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup K
  have hs : LinearIndepOn K id ({v} : Set V) := (linearIndepOn_singleton_iff K).mpr hv
  exact ⟨_, Basis.extend hs, ⟨v, hs.subset_extend _ rfl⟩, Basis.extend_apply_self hs _⟩

end DivisionRing

section Semiring

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

/-- **A vector whose only possibly nonzero coordinate is the `i`-th one is that coordinate times
the `i`-th basis vector.** -/
theorem eq_smul_of_repr_support_subset_singleton (b : Basis ι R M) {w : M} {i : ι}
    (h : (b.repr w).support ⊆ {i}) : w = b.repr w i • b i :=
  calc w = b.repr.symm (b.repr w) := (b.repr.symm_apply_apply w).symm
    _ = b.repr.symm (Finsupp.single i (b.repr w i)) :=
        congrArg _ (Finsupp.support_subset_singleton.1 h)
    _ = b.repr w i • b i := b.repr_symm_single i _

/-- A vector lies in the span of the basis vectors `b i`, `i ∈ s`, exactly when its coordinates
outside `s` vanish. -/
theorem mem_span_image_iff_repr_eq_zero (b : Basis ι R M) {s : Set ι} {w : M} :
    w ∈ Submodule.span R (b '' s) ↔ ∀ i ∉ s, b.repr w i = 0 :=
  b.mem_span_image.trans Finsupp.support_subset_iff

/-- If two linear combinations of the disjoint coordinate blocks of a basis indexed by a sum
agree, both coefficient families are zero. -/
theorem eq_zero_of_linearCombination_inl_eq_inr {κ : Type*} [Fintype ι] [Fintype κ]
    (b : Basis (ι ⊕ κ) R M) (x : ι → R) (y : κ → R)
    (h : Fintype.linearCombination R (b ∘ Sum.inl) x =
      Fintype.linearCombination R (b ∘ Sum.inr) y) : x = 0 ∧ y = 0 := by
  let e := Fintype.linearCombination R (b ∘ Sum.inl)
  let f := Fintype.linearCombination R (b ∘ Sum.inr)
  have he := linearIndependent_iff_injective_fintypeLinearCombination.mp
    (b.linearIndependent.comp _ Sum.inl_injective)
  have hf := linearIndependent_iff_injective_fintypeLinearCombination.mp
    (b.linearIndependent.comp _ Sum.inr_injective)
  have hdis : Disjoint (LinearMap.range e) (LinearMap.range f) := by
    simp only [e, f, Fintype.range_linearCombination, Set.range_comp]
    refine b.linearIndependent.disjoint_span_image (Set.disjoint_left.mpr ?_)
    rintro z ⟨i, rfl⟩ ⟨j, h⟩
    exact Sum.inr_ne_inl h
  have hx : e x = 0 := Submodule.disjoint_def.mp hdis (e x) ⟨x, rfl⟩ ⟨y, h.symm⟩
  exact ⟨he (hx.trans (e.map_zero).symm), hf (h.symm.trans (hx.trans (f.map_zero).symm))⟩

/-- A linear map `f` sends the span of the vectors `v j`, `j ∈ t`, into the span of the basis
vectors `b i`, `i ∈ s`, exactly when for each `j ∈ t` the coordinates of `f (v j)` outside `s`
vanish. -/
theorem map_span_image_le_iff {κ N S : Type*} [Semiring S] {σ : S →+* R}
    [RingHomSurjective σ] [AddCommMonoid N] [Module S N] (b : Basis ι R M)
    (f : N →ₛₗ[σ] M) {v : κ → N} {s : Set ι} {t : Set κ} :
    (Submodule.span S (v '' t)).map f ≤ Submodule.span R (b '' s) ↔
      ∀ j ∈ t, ∀ i ∉ s, b.repr (f (v j)) i = 0 := by
  simp only [Submodule.map_span_le, Set.forall_mem_image, b.mem_span_image_iff_repr_eq_zero]

/-- A linear map carrying one basis to another preserves the corresponding coordinates. -/
theorem repr_map_eq_of_map_basis {N F : Type*} [AddCommMonoid N] [Module R N]
    [FunLike F M N] [LinearMapClass F R M N]
    (b : Basis ι R M) (c : Basis ι R N) (f : F) (hf : ∀ i, f (b i) = c i) (x : M) :
    c.repr (f x) = b.repr x := by
  have h : c.repr.toLinearMap ∘ₗ LinearMap.ofClass f = b.repr.toLinearMap :=
    b.ext fun i ↦ by simp [hf]
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.coe_ofClass] using
    LinearMap.congr_fun h x

/-- Reading a coordinate of `g y` in a basis `b` by expanding `y` in a finite basis `c`.
The multiplication order also applies over noncommutative semirings. -/
theorem repr_apply_eq_sum {κ N F : Type*} [Fintype κ] [AddCommMonoid N] [Module R N]
    [FunLike F N M] [LinearMapClass F R N M]
    (b : Basis ι R M) (c : Basis κ R N) (g : F) (y : N) (k : ι) :
    b.repr (g y) k = ∑ j, c.repr y j * b.repr (g (c j)) k := by
  conv_lhs => rw [← c.sum_repr y]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-- Expanding a vector `x` in a finite basis `b'` and reading its `i`-th coordinate in a basis `b`
writes `b.repr x i` as `∑ j, b'.repr x j * b.repr (b' j) i`, in the multiplication order valid over
a possibly noncommutative semiring (cf. `Module.Basis.sum_repr_mul_repr`). -/
theorem sum_repr_mul_repr' {κ : Type*} [Fintype κ] (b : Basis ι R M) (b' : Basis κ R M)
    (x : M) (i : ι) :
    ∑ j, b'.repr x j * b.repr (b' j) i = b.repr x i :=
  (b.repr_apply_eq_sum b' LinearMap.id x i).symm

/-- The `i`-th coordinate of a combination `∑ j ∈ S, f j • b j` of basis vectors is `f i`, when
`f` vanishes at `i` outside `S`: a `Finset` counterpart of `Module.Basis.repr_sum_self`. -/
theorem repr_finsetSum_smul_self_apply (b : Basis ι R M) (S : Finset ι) (f : ι → R) {i : ι}
    (hf : i ∉ S → f i = 0) : b.repr (∑ j ∈ S, f j • b j) i = f i := by
  classical
  simp only [map_sum, map_smul, repr_self, sum_apply, smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hi
  · rfl
  · exact (hf hi).symm

/-- The coordinates of a linear combination of the vectors of a finite basis with natural
coefficients are these coefficients. -/
theorem repr_sum_nsmul_self_apply [Fintype ι] (b : Basis ι R M) (m : ι → ℕ) (i : ι) :
    b.repr (∑ j, m j • b j) i = m i := by
  simpa only [Nat.cast_smul_eq_nsmul] using congrFun (b.repr_sum_self fun j ↦ (m j : R)) i

/-- The coordinate of a finitely supported combination of scaled basis vectors is the
corresponding coefficient times the scaling factor. -/
theorem repr_finsuppSum_smul_apply (b : Basis ι R M) (c : ι →₀ R) (f : ι → R) (i : ι) :
    b.repr (c.sum fun j r ↦ r • (f j • b j)) i = c i * f i := by
  rw [Finsupp.sum]
  simp only [smul_smul]
  exact b.repr_finsetSum_smul_self_apply c.support (fun j ↦ c j * f j) fun hi ↦ by
    rw [Finsupp.notMem_support_iff.mp hi, zero_mul]

/-- The coordinates of a combination `∑ j ∈ s, w j • b (f j)` of distinct basis vectors at the
indices `f j` are its coefficients. For `f` the identity and `s` the whole index type this is
`Module.Basis.repr_sum_self`. -/
theorem repr_sum_smul_apply_of_injOn {κ : Type*} (b : Basis ι R M) {s : Finset κ} {f : κ → ι}
    (hf : Set.InjOn f s) (w : κ → R) {k : κ} (hk : k ∈ s) :
    b.repr (∑ j ∈ s, w j • b (f j)) (f k) = w k := by
  rw [← b.coord_apply, map_sum, Finset.sum_eq_single_of_mem k hk]
  · simp
  · intro j hj hjk
    simp [hf.ne hj hk hjk]

/-- The coordinates of a combination `∑ j ∈ s, w j • b (f j)` of basis vectors vanish outside the
image of `s` under `f`. -/
theorem repr_sum_smul_apply_eq_zero_of_notMem_image {κ : Type*} (b : Basis ι R M) {s : Finset κ}
    {f : κ → ι} (w : κ → R) {i : ι} (hi : i ∉ f '' s) :
    b.repr (∑ j ∈ s, w j • b (f j)) i = 0 := by
  rw [← b.coord_apply, map_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have : f j ≠ i := fun h ↦ hi ⟨j, hj, h⟩
  simp [this]

/-- Expanding a finite linear combination `∑ j ∈ s, c j • u j` in a finite basis `b`.
The multiplication order holds over any (possibly noncommutative) semiring. -/
theorem sum_smul_eq_sum_repr {κ : Type*} [Fintype κ] (b : Basis κ R M) (s : Finset ι)
    (c : ι → R) (u : ι → M) :
    ∑ j ∈ s, c j • u j = ∑ i, (∑ j ∈ s, c j * b.repr (u j) i) • b i := by
  rw [← b.sum_repr (∑ j ∈ s, c j • u j)]
  simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-- Two compositions of linear maps agree everywhere if they agree on every vector of a basis. -/
theorem comp_apply_eq_of_apply {M' N N' F₁ F₂ G₁ G₂ : Type*}
    [AddCommMonoid M'] [Module R M'] [AddCommMonoid N] [Module R N]
    [AddCommMonoid N'] [Module R N']
    [FunLike F₁ M M'] [LinearMapClass F₁ R M M']
    [FunLike F₂ M' N'] [LinearMapClass F₂ R M' N']
    [FunLike G₁ M N] [LinearMapClass G₁ R M N]
    [FunLike G₂ N N'] [LinearMapClass G₂ R N N']
    (b : Basis ι R M) (f₂ : F₂) (f₁ : F₁) (g₂ : G₂) (g₁ : G₁)
    (h : ∀ i, f₂ (f₁ (b i)) = g₂ (g₁ (b i))) (x : M) : f₂ (f₁ x) = g₂ (g₁ x) :=
  LinearMap.congr_fun
    (b.ext (f₁ := (LinearMap.ofClass f₂).comp (LinearMap.ofClass f₁))
      (f₂ := (LinearMap.ofClass g₂).comp (LinearMap.ofClass g₁)) h) x

/-- The coordinates with respect to the basis `b.map f` transported along a linear equivalence
`f` are the coordinates with respect to `b` of the vector transported back along `f`. Not a simp
lemma: simp already unfolds the left side through `Module.Basis.coord_apply`. -/
theorem coord_map_apply {N : Type*} [AddCommMonoid N] [Module R N] (b : Basis ι R M)
    (f : M ≃ₗ[R] N) (i : ι) (x : N) :
    (b.map f).coord i x = b.coord i (f.symm x) := by
  simp only [coord_apply, map_repr, LinearEquiv.trans_apply]

/-- The coordinates in a basis `b'` of the image of `x` under the linear equivalence
`b.equiv b' e` are the coordinates of `x` in `b` reindexed along `e`. -/
@[simp]
theorem repr_equiv_apply {ι' N : Type*} [AddCommMonoid N] [Module R N]
    (b : Basis ι R M) (b' : Basis ι' R N) (e : ι ≃ ι') (x : M) :
    b'.repr (b.equiv b' e x) = (b.repr x).equivMapDomain e := by
  simpa only [repr_reindex] using
    (b.reindex e).repr_map_eq_of_map_basis b' (b.equiv b' e) (fun i ↦ by simp) x

/-- For a basis indexed by a subsingleton type, the coordinate along any basis vector is
bijective, since it is the only coordinate. -/
theorem coord_bijective_of_subsingleton [Subsingleton ι] (b : Basis ι R M) (i : ι) :
    Function.Bijective (b.coord i) :=
  (b.repr.trans (Finsupp.uniqueLinearEquiv R R i)).bijective

/-- The coordinate functional of the singleton basis `1` of `R`, indexed by a type with a unique
element, is the identity. -/
@[simp]
theorem coord_singleton [Unique ι] (i : ι) : (Basis.singleton ι R).coord i = LinearMap.id := by
  ext
  simp

/-- Reindexing a basis along `e` and then along `e'` is reindexing it along `e.trans e'`. -/
@[simp]
theorem reindex_reindex {ι' ι'' : Type*} (b : Basis ι R M) (e : ι ≃ ι') (e' : ι' ≃ ι'') :
    (b.reindex e).reindex e' = b.reindex (e.trans e') :=
  Basis.eq_of_apply_eq fun _ ↦ by simp

/-- The coordinate functional of a reindexed basis at `i` is the one of the basis at the preimage of
`i`. -/
@[simp]
theorem coord_reindex {κ : Type*} (b : Basis ι R M) (e : ι ≃ κ) (i : κ) :
    (b.reindex e).coord i = b.coord (e.symm i) := by
  ext m
  simp

/-- A family `v : κ → M` whose `k`-th member has the Kronecker-delta coordinates
`Finsupp.single k 1 l` at the indices `j l` is linearly independent. -/
theorem linearIndependent_of_repr_eq_single {κ : Type*} (b : Basis ι R M) {j : κ → ι}
    {v : κ → M} (hv : ∀ k l, b.repr (v k) (j l) = Finsupp.single k 1 l) :
    LinearIndependent R v := by
  classical
  let π : M →ₗ[R] (κ → R) := LinearMap.pi fun l ↦ b.coord (j l)
  have hπ : π ∘ v = fun k ↦ Pi.single k 1 := by
    funext k l
    exact (hv k l).trans (congrFun (Finsupp.coe_single k (1 : R)) l)
  exact LinearIndependent.of_comp π (hπ ▸ Pi.linearIndependent_single_one κ R)

/-- Let `b` be a basis indexed by `s` and `t` a finset containing the basis index `k`.
If `u` agrees with `b` on `s ∩ t` and `θ` vanishes on `t` outside `s`, the coordinate sum
`∑ j ∈ t, b.repr (u j) k • θ j` is `θ k`. The action on `N` need not distribute over addition. -/
theorem sum_repr_smul_eq_of_forall_notMem {κ N : Type*} [AddCommMonoid N] [MulActionWithZero R N]
    {s : Set κ} (b : Basis s R M) (t : Finset κ) {u : κ → M}
    (hb : ∀ j : s, (j : κ) ∈ t → b j = u j)
    {θ : κ → N} (hθ : ∀ j ∈ t, j ∉ s → θ j = 0) {k : s} (hk : (k : κ) ∈ t) :
    ∑ j ∈ t, b.repr (u j) k • θ j = θ k := by
  rw [Finset.sum_eq_single_of_mem (k : κ) hk]
  · rw [← hb k hk, b.repr_self, Finsupp.single_eq_same, one_smul]
  · intro j hjt hjk
    by_cases hj : j ∈ s
    · -- Distinct members of `s` index distinct basis vectors.
      have hne : (⟨j, hj⟩ : s) ≠ k := fun h ↦ hjk (by rw [← h])
      rw [← hb ⟨j, hj⟩ hjt, b.repr_self, Finsupp.single_eq_of_ne' hne, zero_smul]
    · rw [hθ j hjt hj, smul_zero]

end Semiring

/-- Expand the image of a finite linear combination in a basis `b` of the target.
The coordinates of `f (u j)` multiply `c j` on the left, as in a matrix-vector product. -/
theorem map_sum_smul {ι κ R M N F : Type*} [CommSemiring R] [Fintype κ]
    [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
    [FunLike F M N] [LinearMapClass F R M N] (b : Basis κ R N) (f : F)
    (s : Finset ι) (c : ι → R) (u : ι → M) :
    f (∑ j ∈ s, c j • u j) = ∑ i, (∑ j ∈ s, b.repr (f (u j)) i * c j) • b i := by
  simpa only [map_sum, map_smul, mul_comm (c _)] using
    b.sum_smul_eq_sum_repr s c (fun j ↦ f (u j))

section Submodule

variable {ι R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {U : Submodule R M}

/-- The vectors of a basis of a submodule `U`, viewed in the ambient module, are linearly
independent. -/
theorem linearIndependent_coe_basis (b : Basis ι R U) :
    LinearIndependent R fun i ↦ (b i : M) :=
  b.linearIndependent.map_injOn U.subtype U.injective_subtype.injOn

/-- The vectors of a basis of a submodule `U`, viewed in the ambient module, span `U`. -/
@[simp]
theorem span_range_coe (b : Basis ι R U) :
    Submodule.span R (Set.range fun i ↦ (b i : M)) = U := by
  have h := congrArg (Submodule.map U.subtype) b.span_eq
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h

/-- The images under a semilinear map `f` (with surjective ring homomorphism) of the vectors of a
basis of a submodule `U`, viewed in the ambient module, span the image of `U`. -/
@[simp]
theorem span_range_map_coe {S N : Type*} [Semiring S] {σ : R →+* S} [RingHomSurjective σ]
    [AddCommMonoid N] [Module S N] (b : Basis ι R U) (f : M →ₛₗ[σ] N) :
    Submodule.span S (Set.range fun i ↦ f (b i)) = U.map f := by
  have h := congrArg (Submodule.map f) b.span_range_coe
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-- A semilinear map with surjective scalar homomorphism that is injective on a submodule `U`
sends a basis of `U` to a linearly independent family over the target semiring. -/
theorem linearIndependent_map_coe_basis {S N : Type*} [Semiring S] {σ : R →+* S}
    [RingHomSurjective σ] [AddCommMonoid N] [Module S N] (b : Basis ι R U)
    {f : M →ₛₗ[σ] N} (hf : Set.InjOn f U) :
    LinearIndependent S fun i ↦ f (b i) :=
  b.linearIndependent.map_of_surjective_injectiveₛ σ (f.domRestrict U).toAddMonoidHom
    σ.surjective (Set.injOn_iff_injective.mp hf) (f.domRestrict U).map_smulₛₗ

/-- The range of a semilinear map (with surjective ring homomorphism) is spanned by its values on a
basis. -/
theorem range_eq_span_comp {S N : Type*} [Semiring S] {σ : R →+* S} [RingHomSurjective σ]
    [AddCommMonoid N] [Module S N] (b : Basis ι R M) (f : M →ₛₗ[σ] N) :
    LinearMap.range f = Submodule.span S (Set.range (f ∘ b)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]

/-- A linearly independent family `v` spanning a submodule `U` is a basis of `U`. -/
noncomputable def ofSpanEq {v : ι → M} (hv : LinearIndependent R v)
    (h : Submodule.span R (Set.range v) = U) : Basis ι R U :=
  (Basis.span hv).map (LinearEquiv.ofEq _ _ h)

/-- The vectors of `Module.Basis.ofSpanEq hv h`, viewed in the ambient module, are those of `v`. -/
@[simp]
theorem coe_ofSpanEq {v : ι → M} (hv : LinearIndependent R v)
    (h : Submodule.span R (Set.range v) = U) (i : ι) : (ofSpanEq hv h i : M) = v i := by
  simp [ofSpanEq, Basis.span_apply]

/-- An ambient vector belonging to a submodule `U` expands in any finite basis of `U`. -/
theorem eq_sum_repr_smul_of_mem [Fintype ι] (b : Basis ι R U) {x : M} (hx : x ∈ U) :
    x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : M) := by
  simpa only [map_sum, Submodule.coe_subtype, SetLike.val_smul] using
    congrArg U.subtype (b.sum_repr ⟨x, hx⟩).symm

/-- If the basis vectors `b (Sum.inl i)` form a basis `e` of a submodule `U`, then a vector lies in
`U` exactly when its coordinates at all indices `Sum.inr j` vanish. -/
theorem mem_iff_forall_repr_inr_eq_zero {κ : Type*} (b : Basis (ι ⊕ κ) R M) {e : Basis ι R U}
    (hbe : ∀ i, b (Sum.inl i) = e i) {x : M} :
    x ∈ U ↔ ∀ j : κ, b.repr x (Sum.inr j) = 0 := by
  have hU : U = Submodule.span R (b '' Set.range Sum.inl) := by
    rw [← e.span_range_coe, ← Set.range_comp]
    congr 1; ext y; simp [Function.comp_def, hbe]
  rw [hU, b.mem_span_image_iff_repr_eq_zero]
  simp only [← Set.mem_compl_iff, Set.compl_range_inl, Set.forall_mem_range]

end Submodule

section Int

variable {ι : Type*}

/-- An additive map evaluated at a vector is the sum of its values on a finite integer basis,
weighted by the coordinates. -/
theorem apply_eq_sum_repr_zsmul {M N F : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] [Fintype ι] (b : Basis ι ℤ M) (f : F) (y : M) :
    f y = ∑ l, b.repr y l • f (b l) := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_zsmul]

/-- A `ℤ`-basis of an abelian group generates it as an additive group. -/
@[simp]
theorem addSubgroupClosure_range_eq_top {M : Type*} [AddCommGroup M] (b : Basis ι ℤ M) :
    AddSubgroup.closure (Set.range b) = ⊤ := by
  rw [← Submodule.span_int_eq_addSubgroupClosure, b.span_eq, Submodule.top_toAddSubgroup]

/-- A `ℤ`-basis of the additive form of a commutative group generates the group. -/
@[simp]
theorem subgroupClosure_range_toMul_eq_top {G : Type*} [CommGroup G]
    (b : Basis ι ℤ (Additive G)) : Subgroup.closure (Set.range fun i ↦ (b i).toMul) = ⊤ := by
  apply Subgroup.toAddSubgroup.injective
  rw [Subgroup.toAddSubgroup_closure, map_top, ← b.addSubgroupClosure_range_eq_top,
    Set.range_comp', Additive.toMul.injective.preimage_image]

/-- An additive map preserving one cannot vanish on an integer basis if `1 ≠ 0` in the target.
The basis need not be finite. -/
theorem addMonoidHom_comp_ne_zero {R S F : Type*} [AddCommGroup R] [One R]
    [AddMonoid S] [One S] [NeZero (1 : S)] [FunLike F R S]
    [AddMonoidHomClass F R S] [OneHomClass F R S] (b : Basis ι ℤ R) (ψ : F) :
    ⇑ψ ∘ ⇑b ≠ 0 := by
  intro h
  have hψ : (ψ : R →+ S) = 0 := by
    apply AddMonoidHom.eq_of_eqOn_dense b.addSubgroupClosure_range_eq_top
    rintro _ ⟨i, rfl⟩
    exact congrFun h i
  exact NeZero.ne (1 : S) ((map_one ψ).symm.trans (DFunLike.congr_fun hψ 1))

end Int

section Ring

variable {ι R M : Type*} [Ring R]

variable [AddCommGroup M] [Module R M] in
/-- **No basis vector is the negative of a basis vector** over a ring in which `2 ≠ 0`. The
hypothesis is needed: when `2 = 0`, every vector is its own negative. -/
theorem ne_neg (b : Basis ι R M) (h2 : (2 : R) ≠ 0) (i j : ι) : b i ≠ -b j := by
  intro h
  apply h2
  simpa only [map_add, sumCoords_self_apply, one_add_one_eq_two, map_zero] using
    congrArg b.sumCoords (eq_neg_iff_add_eq_zero.mp h)

/-- **Coordinate recovery after eliminating a pivot vector.** If a linear map `f : M → N` sends
each basis vector `e l` to `b (j l)` up to a scalar multiple of a vector `v` whose coordinate at a
pivot index `k₀` (outside the range of an injection `j : ι → κ`) is invertible, then the `r`-th
coordinate of `y : M` in `e` is recovered from the coordinates of `f y` in `b` as
`b.repr (f y) (j r) - b.repr (f y) k₀ * ⅟(b.repr v k₀) * b.repr v (j r)`. This multiplication
order holds over any (possibly noncommutative) ring `R`. -/
theorem repr_eq_sub_mul_invOf_mul [AddCommMonoid M] [Module R M] {κ N F : Type*}
    [AddCommGroup N] [Module R N]
    [FunLike F M N] [LinearMapClass F R M N]
    (e : Basis ι R M) (b : Basis κ R N) (f : F) {j : ι → κ}
    (hj : Function.Injective j) {k₀ : κ} (hk₀ : ∀ l, j l ≠ k₀) {v : N}
    [Invertible (b.repr v k₀)] (hf : ∀ l, f (e l) - b (j l) ∈ R ∙ v) (y : M) (r : ι) :
    e.repr y r = b.repr (f y) (j r) - b.repr (f y) k₀ * ⅟(b.repr v k₀) * b.repr v (j r) := by
  let g : M →ₗ[R] R := b.coord (j r) ∘ₗ LinearMap.ofClass f -
    LinearMap.mulRight R (⅟(b.repr v k₀) * b.repr v (j r)) ∘ₗ
      (b.coord k₀ ∘ₗ LinearMap.ofClass f)
  have h : e.coord r = g := e.ext fun l ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hf l)
    have hfe : f (e l) = b (j l) + s • v := by rw [hs, add_sub_cancel]
    have h₀ : b.repr (b (j l)) k₀ = 0 := by
      rw [b.repr_self, Finsupp.single_eq_of_ne' (hk₀ l)]
    have h₁ : b.repr (b (j l)) (j r) = e.repr (e l) r := by
      rw [b.repr_self, e.repr_self, Finsupp.single_apply_left hj]
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_ofClass,
      LinearMap.mulRight_apply, Basis.coord_apply, hfe, map_add, map_smul, smul_eq_mul, h₀, h₁,
      zero_add, ← mul_assoc, mul_invOf_cancel_right, add_sub_cancel_right]
  simpa [g, mul_assoc] using LinearMap.congr_fun h y

end Ring

section SumInr

variable {ι κ R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] (b : Basis (ι ⊕ κ) R M) (v : κ → N)

/-- A linear map `f : M → N` with prescribed values `f (b (inr j)) = v j` on part of a basis `b` is
determined by its values on the remaining basis vectors `b (inl l)`, and these are arbitrary. -/
noncomputable def constrSumInrEquiv :
    {f : M →ₗ[R] N // ∀ j, f (b (.inr j)) = v j} ≃ (ι → N) where
  toFun f l := f.val (b (.inl l))
  invFun g := ⟨b.constr ℕ (Sum.elim g v), fun j ↦ by rw [constr_basis, Sum.elim_inr]⟩
  left_inv f := Subtype.ext <| b.ext fun i ↦ by rcases i with l | j <;> simp [f.property]
  right_inv g := funext fun l ↦ by simp

/-- The parameter of a linear map records its values on the basis vectors `b (inl l)`. -/
@[simp]
theorem constrSumInrEquiv_apply (f : {f : M →ₗ[R] N // ∀ j, f (b (.inr j)) = v j}) (l : ι) :
    b.constrSumInrEquiv v f l = f.val (b (.inl l)) :=
  (rfl)

/-- The linear map with parameter `g` sends `b (inl l)` to `g l` and `b (inr j)` to `v j`. -/
@[simp]
theorem coe_constrSumInrEquiv_symm_apply (g : ι → N) :
    ((b.constrSumInrEquiv v).symm g).val = b.constr ℕ (Sum.elim g v) :=
  (rfl)

end SumInr

section Algebra

/-- Let `f : A →ₙ+* T` and `g : S →ₙ+* T` be nonunital ring homomorphisms. Suppose `r'`, `c j`
and `v j` lift the images under `f` of the scalar `r`, the scaled coordinates `r * b.repr x j`
and the basis vectors `b j` along `g`. Then `g (∑ j, c j * v j) = g r' * f x`. -/
theorem map_sum_mul_eq_map_mul_apply {ι R A S T G H : Type*} [Fintype ι]
    [CommSemiring R] [Semiring A] [Algebra R A]
    [NonUnitalNonAssocSemiring S] [NonUnitalNonAssocSemiring T]
    [FunLike G S T] [NonUnitalRingHomClass G S T] [FunLike H A T] [NonUnitalRingHomClass H A T]
    (b : Basis ι R A) (g : G) (f : H)
    {x : A} {r : R} {r' : S} {c v : ι → S}
    (hr : f (algebraMap R A r) = g r')
    (hc : ∀ j, f (algebraMap R A (r * b.repr x j)) = g (c j))
    (hv : ∀ j, f (b j) = g (v j)) :
    g (∑ j, c j * v j) = g r' * f x := by
  calc
    g (∑ j, c j * v j)
        = ∑ j, g (c j) * g (v j) := by simp only [map_sum, map_mul]
      _ = ∑ j, f (algebraMap R A (r * b.repr x j)) * f (b j) := by simp only [hc, hv]
      _ = ∑ j, f (algebraMap R A r * (b.repr x j • b j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← map_mul f, map_mul (algebraMap R A), Algebra.smul_def, mul_assoc]
      _ = g r' * f x := by
          rw [← map_sum, ← Finset.mul_sum, b.sum_repr, map_mul, hr]

/-- Evaluating a linear form `b.constr S (algebraMap T F ∘ g)` after clearing denominators of
`b.repr y` by `s` yields `algebraMap T F (∑ j, a j * g j)`. -/
theorem algebraMap_mul_constr_eq_algebraMap_sum
    {T F M ι : Type*} [CommSemiring T] [Semiring F] [Algebra T F]
    (S : Type*) [Semiring S] [Module S F] [SMulCommClass F S F]
    [AddCommMonoid M] [Module F M] [Fintype ι] (b : Basis ι F M) (g : ι → T)
    (y : M) (s : T) (a : ι → T)
    (ha : ∀ j, algebraMap T F (a j) = s • b.repr y j) :
    algebraMap T F s * b.constr S (fun j ↦ algebraMap T F (g j)) y =
      algebraMap T F (∑ j, a j * g j) := by
  rw [b.constr_apply_fintype S, b.equivFun_apply, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_eq_mul, ← mul_assoc,
    ← Algebra.smul_def s (b.repr y j), ← ha j, ← map_mul]

/-- The mirror image of `Module.Basis.repr_smul'`, for multiplication by a scalar on the right. -/
theorem repr_mul_algebraMap {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (b : Basis ι R A) (i : ι) (x : A) (r : R) :
    b.repr (x * algebraMap R A r) i = r * b.repr x i := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_apply, smul_eq_mul]

end Algebra

end Module.Basis
