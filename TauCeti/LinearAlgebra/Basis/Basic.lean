/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis
import TauCeti.Algebra.Module.LinearMap.CompHom

/-!
# Basic lemmas about bases

A vector whose coordinates in a basis vanish outside a single index is that one coordinate times
the corresponding basis vector.  This repackages `Module.Basis.repr_symm_single`, which it runs
through in the same direction, for the common situation where what one holds is a bound on the
support rather than an explicit `Finsupp.single`.

The coordinate and linear-map lemmas hold over a semiring of scalars. For a finite integer basis of
an additive group, we also express an additive map in coordinates. A ring homomorphism's values on
an integer basis cannot all vanish when its target is nontrivial. Over a ring in which `2 ≠ 0`, no
basis vector is the negative of a basis vector. For a basis indexed by a sum `ι ⊕ κ`, the linear
maps with prescribed values on the vectors indexed by `κ` are parametrized by their values on the
vectors indexed by `ι`.

## Main results

* `Module.Basis.eq_smul_of_repr_support_subset_singleton`: a vector supported on one coordinate is
  that coordinate times the corresponding basis vector.
* `Module.Basis.sum_repr_mul_repr'`: expanding a vector in a finite basis `b'` and reading a
  coordinate in a basis `b`, in the multiplication order valid over a noncommutative semiring.
* `Module.Basis.repr_finsetSum_smul_self_apply`: the coordinates of a combination of basis vectors
  over a `Finset` are its coefficients.
* `Module.Basis.intertwines_of_apply`: a linear map that intertwines two endomorphisms on a basis
  intertwines them everywhere.
* `Module.Basis.coord_map_apply`: the coordinates with respect to a basis transported along a
  linear equivalence are the coordinates of the vector transported back.
* `Module.Basis.coord_injective_of_subsingleton`: for a basis indexed by a subsingleton type, the
  coordinate along any basis vector is injective.
* `Module.Basis.linearIndependent_coe_basis`: the vectors of a basis of a submodule `U`, viewed in
  the ambient module, are linearly independent.
* `Module.Basis.span_range_coe`: the vectors of a basis of a submodule `U`, viewed in the ambient
  module, span `U`.
* `Module.Basis.span_range_map_coe`, `Module.Basis.linearIndependent_map_coe_basis`: their images
  under a linear map `f` span the image of `U`, and are linearly independent when `f` is injective
  on `U`.
* `Module.Basis.range_eq_span_comp`: the range of a linear map is spanned by its values on a basis.
* `Module.Basis.ofSpanEq`: a linearly independent family spanning a submodule `U` is a basis of `U`.
* `Module.Basis.eq_sum_repr_smul_of_mem`: an ambient vector in a submodule `U` expands as the
  coordinate sum of any finite basis of `U`.
* `Module.Basis.repr_eq_zero_of_mem_of_notMem`: a vector of a submodule spanned by basis vectors has
  zero coordinate at every basis vector outside the submodule.
* `Module.Basis.repr_inr_eq_zero_of_mem`: if the basis vectors at the indices `Sum.inl i` form a
  basis of a submodule `U`, the vectors of `U` have zero coordinates at the indices `Sum.inr j`.
* `Module.Basis.linearIndependent_of_repr_eq_single`: a family indexed by a finite set `S` of
  indices, whose `s`-th member has the coordinates of `b s` at the indices in `S`, is linearly
  independent.
* `Module.Basis.sum_repr_smul_eq_of_forall_notMem`: for a basis `b` indexed by a set `s` of indices
  of a family `u` with `b j = u j`, and `θ` vanishing outside `s`, the `k`-th coordinate sum
  `Σ_j b.repr (u j) k • θ j` is `θ k`.
* `Module.Basis.apply_eq_sum_repr_zsmul`: an additive map evaluated at a vector is the sum of its
  values on a finite integer basis, weighted by the coordinates.
* `Module.Basis.ringHom_comp_ne_zero`: the values of a ring homomorphism to a nontrivial ring on
  an integer basis do not all vanish.
* `Module.Basis.map_sum_mul_eq_map_mul_apply`: pushing a scaled finite-basis expansion of an
  algebra element through a ring homomorphism `f` when scalar multiples of the coordinates and the
  basis vectors lift through a ring homomorphism `g`.
* `Module.Basis.ne_neg`: over a ring in which `2 ≠ 0`, no basis vector is the negative of a basis
  vector.
* `Module.Basis.repr_eq_sub_mul_invOf_mul`: recovering the coordinates of a vector in a basis `e`
  from the coordinates of its image under a linear map `f` in a basis `b`, when `f (e l)` equals
  `b (j l)` up to a multiple of a vector `v` with an invertible coordinate at a pivot index `k₀`.
* `Module.Basis.constrSumInrEquiv`: the linear maps with prescribed values on the basis vectors
  `b (inr j)` correspond to their values on the basis vectors `b (inl l)`.
* `Module.Basis.algebraMap_sum_mul_eq_mul` and
  `Module.Basis.algebraMap_mul_constr_eq_algebraMap_sum`: coordinate-clearing identities for a
  finite basis over an algebra `F` of a commutative semiring `T`.
* `Module.Basis.repr_mul_algebraMap`: the coordinates of `x * algebraMap R A r` in a basis of an
  `R`-algebra `A` are `r` times those of `x`.
* `Module.Basis.sum_coord_add_smul`: a vector whose coordinates in a basis `B` are those of `X`
  plus the matrix of a linear map `Z` applied to `v` is `X + Z (∑ j, v j • b j)`.
* `Module.Basis.map_sum_smul`: a linear map applied to `∑ i, c i • b i`, expanded in `b`.
* `Module.Basis.semilinearEquivFun`: evaluating `σ`-semilinear maps on a basis gives an
  `S`-linear equivalence `(M →ₛₗ[σ] M') ≃ₗ[S] (ι → M')`.

## References

* `Module.Basis.semilinearEquivFun` is adapted and generalized from `New.Period.evalOnBasis` in
  `grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

namespace Module.Basis

variable {ι K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]

/-- **A vector whose only possibly nonzero coordinate is the `i`-th one is that coordinate times
the `i`-th basis vector.** -/
theorem eq_smul_of_repr_support_subset_singleton (b : Module.Basis ι K V) {w : V} {i : ι}
    (h : (b.repr w).support ⊆ {i}) : w = b.repr w i • b i :=
  calc w = b.repr.symm (b.repr w) := (b.repr.symm_apply_apply w).symm
    _ = b.repr.symm (Finsupp.single i (b.repr w i)) :=
        congrArg _ (Finsupp.support_subset_singleton.1 h)
    _ = b.repr w i • b i := b.repr_symm_single i _

/-- A linear map carrying one basis to another preserves the corresponding coordinates. -/
theorem repr_map_eq_of_map_basis
    {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N]
    (b : Module.Basis ι R M) (c : Module.Basis ι R N) (f : M →ₗ[R] N)
    (hf : ∀ i, f (b i) = c i) (x : M) : c.repr (f x) = b.repr x := by
  have h : c.repr.toLinearMap ∘ₗ f = b.repr.toLinearMap := by
    apply b.ext
    intro i
    exact (congrArg c.repr (hf i)).trans
      ((c.repr_self i).trans (b.repr_self i).symm)
  exact DFunLike.congr_fun h x

/-- A coefficient of a composite is the sum of products of coefficients through a finite
intermediate basis. The multiplication order also applies over noncommutative semirings. -/
theorem repr_comp_apply_apply {κ W : Type*} [Fintype κ] [AddCommMonoid W] [Module K W]
    (b : Basis ι K V) (c : Basis κ K W) (f : V →ₗ[K] W) (g : W →ₗ[K] V) (i k : ι) :
    b.repr ((g ∘ₗ f) (b i)) k =
      ∑ j, c.repr (f (b i)) j * b.repr (g (c j)) k := by
  conv_lhs => rw [LinearMap.comp_apply, ← c.sum_repr (f (b i))]
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply,
    Finsupp.smul_apply, smul_eq_mul]

/-- Expanding a vector `x` in a finite basis `b'` and reading its `i`-th coordinate in a basis `b`
writes `b.repr x i` as `∑ j, b'.repr x j * b.repr (b' j) i`, in the multiplication order valid over
a possibly noncommutative semiring (cf. `Module.Basis.sum_repr_mul_repr`). -/
theorem sum_repr_mul_repr' {κ : Type*} [Fintype κ] (b : Basis ι K V) (b' : Basis κ K V)
    (x : V) (i : ι) :
    ∑ j, b'.repr x j * b.repr (b' j) i = b.repr x i := by
  have h := congrArg (fun y ↦ b.repr y i) (b'.sum_repr x)
  simpa only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul] using h

/-- The `i`-th coordinate of a combination `∑ j ∈ S, f j • b j` of basis vectors is `f i`, when
`f` vanishes at `i` outside `S`: a `Finset` counterpart of `Module.Basis.repr_sum_self`. -/
theorem repr_finsetSum_smul_self_apply (b : Basis ι K V) (S : Finset ι) (f : ι → K) {i : ι}
    (hf : i ∉ S → f i = 0) : b.repr (∑ j ∈ S, f j • b j) i = f i := by
  classical
  simp only [map_sum, map_smul, repr_self, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · exact (hf hi).symm

/-- A linear map intertwines two endomorphisms if it does so on every vector of a basis. -/
theorem intertwines_of_apply {W : Type*} [AddCommMonoid W] [Module K W]
    (b : Module.Basis ι K V) (e : V →ₗ[K] W) (f : Module.End K V) (g : Module.End K W)
    (h : ∀ i, e (f (b i)) = g (e (b i))) (x : V) : e (f x) = g (e x) := by
  have hmap : e.comp f = g.comp e := by
    apply b.ext
    intro i
    simpa only [LinearMap.comp_apply] using h i
  exact LinearMap.congr_fun hmap x

/-- The coordinates with respect to the basis `b.map f` transported along a linear equivalence
`f` are the coordinates with respect to `b` of the vector transported back along `f`. Not a simp
lemma: simp already unfolds the left side through `Module.Basis.coord_apply`. -/
theorem coord_map_apply {R M M' ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] (b : Module.Basis ι R M) (f : M ≃ₗ[R] M') (i : ι) (x : M') :
    (b.map f).coord i x = b.coord i (f.symm x) := by
  simp only [coord_apply, map_repr, LinearEquiv.trans_apply]

/-- For a basis indexed by a subsingleton type, the coordinate along any basis vector is
injective, since it is the only coordinate. -/
theorem coord_injective_of_subsingleton [Subsingleton ι] (b : Module.Basis ι K V) (i : ι) :
    Function.Injective (b.coord i) := fun w w' h ↦
  b.ext_elem fun j ↦ by simpa [Subsingleton.elim j i] using h

/-- A family of vectors indexed by a finite set `S` of indices, whose `s`-th member has the
coordinates of `b s` at the indices in `S`, is linearly independent. -/
theorem linearIndependent_of_repr_eq_single {b : Module.Basis ι K V} {S : Finset ι} {v : S → V}
    (hv : ∀ s : S, ∀ t ∈ S, b.repr (v s) t = Finsupp.single (s : ι) 1 t) :
    LinearIndependent K v := by
  classical
  let π : V →ₗ[K] (S → K) := LinearMap.pi fun t ↦ b.coord t
  have hπ : π ∘ v = fun s ↦ Pi.single s 1 := by
    funext s t
    simp only [Function.comp_apply, π, LinearMap.pi_apply, coord_apply]
    rw [hv s t t.property]
    by_cases hst : t = s
    · simp [hst]
    · rw [Finsupp.single_eq_of_ne (fun h : (t : ι) = s ↦ hst (Subtype.ext h)),
        Pi.single_eq_of_ne hst]
  exact LinearIndependent.of_comp π (hπ ▸ Pi.linearIndependent_single_one S K)

/-- Let `b` be a basis indexed by a set `s` of indices of a family `u` with `b j = u j`. For `θ`
vanishing outside `s`, the `k`-th coordinate `Σ_j b.repr (u j) k • θ j` of the combination of the
`θ j` in the basis `b` is `θ k`. -/
theorem sum_repr_smul_eq_of_forall_notMem {κ M : Type*} [Fintype κ] [AddCommMonoid M]
    [Module K M] {s : Set κ} (b : Module.Basis s K V) {u : κ → V} (hb : ∀ j, b j = u j)
    {θ : κ → M} (hθ : ∀ j ∉ s, θ j = 0) (k : s) : ∑ j, b.repr (u j) k • θ j = θ k := by
  rw [Finset.sum_eq_single (k : κ)]
  · rw [← hb k, b.repr_self, Finsupp.single_eq_same, one_smul]
  · intro j _ hjk
    by_cases hj : j ∈ s
    · -- Distinct members of `s` index distinct basis vectors.
      have hne : (⟨j, hj⟩ : s) ≠ k := fun h ↦ hjk (by rw [← h])
      rw [← hb ⟨j, hj⟩, b.repr_self, Finsupp.single_eq_of_ne' hne, zero_smul]
    · rw [hθ j hj, smul_zero]
  · simp

section Submodule

variable {R M n : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {U : Submodule R M}

/-- The vectors of a basis of a submodule `U`, viewed in the ambient module, are linearly
independent. -/
theorem linearIndependent_coe_basis (b : Module.Basis n R U) :
    LinearIndependent R fun i ↦ (b i : M) :=
  b.linearIndependent.map_injOn U.subtype U.injective_subtype.injOn

/-- The vectors of a basis of a submodule `U`, viewed in the ambient module, span `U`. -/
@[simp]
theorem span_range_coe (b : Module.Basis n R U) :
    Submodule.span R (Set.range fun i ↦ (b i : M)) = U := by
  have h := congrArg (Submodule.map U.subtype) b.span_eq
  rwa [Submodule.map_span, Submodule.map_subtype_top, ← Set.range_comp] at h

/-- The images under a linear map `f` of the vectors of a basis of a submodule `U`, viewed in the
ambient module, span the image of `U`. -/
@[simp]
theorem span_range_map_coe {N : Type*} [AddCommMonoid N] [Module R N] (b : Module.Basis n R U)
    (f : M →ₗ[R] N) : Submodule.span R (Set.range fun i ↦ f (b i)) = U.map f := by
  have h := congrArg (Submodule.map f) b.span_range_coe
  rwa [Submodule.map_span, ← Set.range_comp] at h

/-- The images under a linear map `f`, injective on a submodule `U`, of the vectors of a basis of
`U`, viewed in the ambient module, are linearly independent. -/
theorem linearIndependent_map_coe_basis {N : Type*} [AddCommMonoid N] [Module R N]
    (b : Module.Basis n R U) {f : M →ₗ[R] N} (hf : Set.InjOn f U) :
    LinearIndependent R fun i ↦ f (b i) :=
  b.linearIndependent_coe_basis.map_injOn f (by rwa [b.span_range_coe])

/-- The range of a linear map is spanned by its values on a basis. -/
theorem range_eq_span_comp {N : Type*} [AddCommMonoid N] [Module R N] (b : Module.Basis n R M)
    (f : M →ₗ[R] N) : LinearMap.range f = Submodule.span R (Set.range (f ∘ b)) := by
  rw [LinearMap.range_eq_map, ← b.span_eq, Submodule.map_span, ← Set.range_comp]

/-- A linearly independent family `v` spanning a submodule `U` is a basis of `U`. -/
noncomputable def ofSpanEq {v : n → M} (hv : LinearIndependent R v)
    (h : Submodule.span R (Set.range v) = U) : Module.Basis n R U :=
  (Basis.span hv).map (LinearEquiv.ofEq _ _ h)

/-- The vectors of `Module.Basis.ofSpanEq hv h`, viewed in the ambient module, are those of `v`. -/
@[simp]
theorem coe_ofSpanEq {v : n → M} (hv : LinearIndependent R v)
    (h : Submodule.span R (Set.range v) = U) (i : n) : (ofSpanEq hv h i : M) = v i := by
  simp [ofSpanEq, Basis.span_apply]

/-- An ambient vector belonging to a submodule `U` expands in any finite basis of `U`. -/
theorem eq_sum_repr_smul_of_mem [Fintype n] (b : Module.Basis n R U) {x : M} (hx : x ∈ U) :
    x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : M) := by
  simpa only [map_sum, Submodule.coe_subtype, SetLike.val_smul] using
    congrArg U.subtype (b.sum_repr ⟨x, hx⟩).symm

/-- A vector of a submodule spanned by basis vectors has zero coordinate at every basis vector
outside the submodule. -/
theorem repr_eq_zero_of_mem_of_notMem (cb : Basis ι R M) {S : Submodule R M}
    (hS : S = Submodule.span R (cb '' {j | cb j ∈ S})) {j : ι} (hj : cb j ∉ S) {z : M}
    (hz : z ∈ S) : cb.repr z j = 0 := by
  by_contra hn
  exact hj ((cb.mem_span_image.mp (hS ▸ hz)) (Finsupp.mem_support_iff.mpr hn))

/-- If the basis vectors `b (Sum.inl i)` form a basis `e` of a submodule `U`, then the vectors of
`U` have zero coordinate at every index `Sum.inr j`. -/
theorem repr_inr_eq_zero_of_mem {κ : Type*} (b : Basis (ι ⊕ κ) R M) {e : Basis ι R U}
    (hbe : ∀ i, b (Sum.inl i) = e i) {x : M} (hx : x ∈ U) (j : κ) :
    b.repr x (Sum.inr j) = 0 := by
  have h : b.coord (Sum.inr j) ∘ₗ U.subtype = 0 := e.ext fun i ↦ by simp [← hbe]
  simpa using LinearMap.congr_fun h ⟨x, hx⟩

end Submodule

/-- An additive map evaluated at a vector is the sum of its values on a finite integer basis,
weighted by the coordinates. -/
theorem apply_eq_sum_repr_zsmul {M N F : Type*} [AddCommGroup M] [AddCommGroup N]
    [FunLike F M N] [AddMonoidHomClass F M N] [Fintype ι] (b : Basis ι ℤ M) (f : F) (y : M) :
    f y = ∑ l, b.repr y l • f (b l) := by
  conv_lhs => rw [← b.sum_repr y]
  simp only [map_sum, map_zsmul]

section RingHom

variable {R S : Type*} [NonAssocRing R] [NonAssocRing S] (b : Basis ι ℤ R)

/-- The values of a ring homomorphism to a nontrivial ring on an integer basis do not all
vanish. The basis need not be finite. -/
theorem ringHom_comp_ne_zero [Nontrivial S] (ψ : R →+* S) : ⇑ψ ∘ ⇑b ≠ 0 := fun h ↦ by
  have : ψ.toAddMonoidHom.toIntLinearMap = 0 := b.ext fun l ↦ by simpa using congrFun h l
  simpa using LinearMap.congr_fun this 1

end RingHom

/-- Pushing a scaled finite-basis expansion of an `R`-algebra element `x : A` through a ring
homomorphism `f : A →+* T`: if `r'`, `c j`, and `v j` in `S` lift `f (algebraMap R A r)`,
`f (algebraMap R A (r * b.repr x j))`, and `f (b j)` along a ring homomorphism `g : S →+* T`,
then `g (∑ j, c j * v j) = g r' * f x`. -/
theorem map_sum_mul_eq_map_mul_apply {R A S T G H : Type*} [Fintype ι]
    [CommSemiring R] [Semiring A] [Algebra R A] [Semiring S] [Semiring T]
    [FunLike G S T] [RingHomClass G S T] [FunLike H A T] [RingHomClass H A T]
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
          simp only [map_mul, Algebra.smul_def, mul_assoc]
      _ = g r' * f x := by
          rw [← map_sum, ← Finset.mul_sum, b.sum_repr, map_mul, hr]

section Ring

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- **No basis vector is the negative of a basis vector** over a ring in which `2 ≠ 0`. The
hypothesis is needed: when `2 = 0`, every vector is its own negative. -/
theorem ne_neg (b : Basis ι R M) (h2 : (2 : R) ≠ 0) (i j : ι) : b i ≠ -b j := by
  intro h
  have h' := congrArg (fun x ↦ b.repr x i) h
  simp only [repr_self, map_neg, Finsupp.coe_neg, Pi.neg_apply, Finsupp.single_eq_same] at h'
  by_cases hji : j = i
  · subst hji
    rw [Finsupp.single_eq_same] at h'
    refine h2 ?_
    rw [← one_add_one_eq_two]
    nth_rw 1 [h']
    exact neg_add_cancel 1
  · rw [Finsupp.single_eq_of_ne (Ne.symm hji), neg_zero] at h'
    exact h2 (by rw [← one_add_one_eq_two, h', add_zero])

/-- **Coordinate recovery after eliminating a pivot vector.** If a linear map `f : M →ₗ[R] N` sends
each basis vector `e l` to `b (j l)` up to a scalar multiple of a vector `v` whose coordinate at a
pivot index `k₀` (outside the range of an injection `j : ι → κ`) is invertible, then the `r`-th
coordinate of `y : M` in `e` is recovered from the coordinates of `f y` in `b` as
`b.repr (f y) (j r) - b.repr (f y) k₀ * ⅟(b.repr v k₀) * b.repr v (j r)`. This multiplication
order holds over any (possibly noncommutative) ring `R`. -/
theorem repr_eq_sub_mul_invOf_mul {κ N : Type*} [AddCommGroup N] [Module R N]
    (e : Basis ι R M) (b : Basis κ R N) (f : M →ₗ[R] N) {j : ι → κ}
    (hj : Function.Injective j) {k₀ : κ} (hk₀ : ∀ l, j l ≠ k₀) {v : N}
    [Invertible (b.repr v k₀)] (hf : ∀ l, f (e l) - b (j l) ∈ R ∙ v) (y : M) (r : ι) :
    e.repr y r = b.repr (f y) (j r) - b.repr (f y) k₀ * ⅟(b.repr v k₀) * b.repr v (j r) := by
  let g : M →ₗ[R] R := b.coord (j r) ∘ₗ f -
    LinearMap.mulRight R (⅟(b.repr v k₀) * b.repr v (j r)) ∘ₗ (b.coord k₀ ∘ₗ f)
  have h : e.coord r = g := e.ext fun l ↦ by
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 (hf l)
    have hfe : f (e l) = b (j l) + s • v := by rw [hs, add_sub_cancel]
    have h₀ : b.repr (b (j l)) k₀ = 0 := by
      rw [b.repr_self, Finsupp.single_eq_of_ne' (hk₀ l)]
    have h₁ : b.repr (b (j l)) (j r) = e.repr (e l) r := by
      by_cases hlr : l = r
      · subst hlr; simp
      · rw [b.repr_self, e.repr_self, Finsupp.single_eq_of_ne' (hj.ne hlr),
          Finsupp.single_eq_of_ne' hlr]
    simp only [g, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      Basis.coord_apply, hfe, map_add, map_smul, smul_eq_mul, h₀, h₁, zero_add, ← mul_assoc,
      mul_invOf_cancel_right, add_sub_cancel_right]
  simpa [g, mul_assoc] using LinearMap.congr_fun h y

end Ring

section SumInr

variable {κ R M N : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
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

section SemilinearEquivFun

variable {ι R S M M' : Type*} [Semiring R] [CommSemiring S]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
  (b : Basis ι R M) (σ : R →+* S)

/-- Evaluating a `σ`-semilinear map `M →ₛₗ[σ] M'` on an `R`-basis `b : Basis ι R M` gives an
`S`-linear equivalence `(M →ₛₗ[σ] M') ≃ₗ[S] (ι → M')`.

Adapted and generalized from `New.Period.evalOnBasis` in
`grh/src/Lib/PadicHodge/Crystalline/HodgeTateForms.lean` of grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC). -/
noncomputable def semilinearEquivFun : (M →ₛₗ[σ] M') ≃ₗ[S] (ι → M') :=
  letI : Module R M' := Module.compHom M' σ
  haveI : SMulCommClass R S M' := SMul.comp.smulCommClass σ
  have hM' : ∀ (a : R) (m : M'), a • m = σ a • m := fun a m ↦
    MulAction.compHom_smul_def σ.toMonoidHom a m
  let toLinear : (M →ₛₗ[σ] M') ≃ₗ[S] (M →ₗ[R] M') :=
    { toFun := fun f ↦ f.toLinearMapOfCompHom hM'
      invFun := fun g ↦ g.toSemilinearMapOfCompHom hM'
      left_inv := fun f ↦ LinearMap.ext fun x ↦ by
        simp [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toSemilinearMapOfCompHom]
      right_inv := fun g ↦ LinearMap.ext fun x ↦ by
        simp [LinearMap.coe_toLinearMapOfCompHom, LinearMap.coe_toSemilinearMapOfCompHom]
      map_add' := fun f₁ f₂ ↦ LinearMap.ext fun x ↦ by
        simp [LinearMap.coe_toLinearMapOfCompHom]
      map_smul' := fun c f ↦ LinearMap.ext fun x ↦ by
        simp [LinearMap.coe_toLinearMapOfCompHom] }
  toLinear.trans (b.constr S).symm

/-- Forward evaluation of `Module.Basis.semilinearEquivFun` evaluates the semilinear map on the
basis vectors. -/
@[simp]
theorem semilinearEquivFun_apply (f : M →ₛₗ[σ] M') (i : ι) :
    b.semilinearEquivFun σ f i = f (b i) := by
  let _ : Module R M' := Module.compHom M' σ
  have _ : SMulCommClass R S M' := SMul.comp.smulCommClass σ
  simp only [semilinearEquivFun, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, b.constr_symm_apply, LinearMap.coe_toLinearMapOfCompHom]

/-- Applying the inverse of `Module.Basis.semilinearEquivFun` to a tuple `v` gives a semilinear
map taking `b i` to `v i`. -/
@[simp]
theorem semilinearEquivFun_symm_apply_basis (v : ι → M') (i : ι) :
    (b.semilinearEquivFun σ).symm v (b i) = v i := by
  simpa only [semilinearEquivFun_apply] using
    congrFun ((b.semilinearEquivFun σ).apply_symm_apply v) i

/-- Coordinate formula for the inverse of `Module.Basis.semilinearEquivFun` at an arbitrary vector
`x : M`. -/
theorem semilinearEquivFun_symm_apply (v : ι → M') (x : M) :
    (b.semilinearEquivFun σ).symm v x = (b.repr x).sum fun i r ↦ σ r • v i := by
  let _ : Module R M' := Module.compHom M' σ
  have _ : SMulCommClass R S M' := SMul.comp.smulCommClass σ
  simpa only [semilinearEquivFun, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm,
    LinearEquiv.coe_symm_mk, LinearMap.coe_toSemilinearMapOfCompHom,
    MulAction.compHom_smul_def, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass] using
    b.constr_apply S v x

end SemilinearEquivFun

section Algebra

/-- Clearing denominators of `b.repr y` by `s` expresses `algebraMap T' F' (ψ s) * φ y` as
`algebraMap T' F' (∑ j, ψ (a j) * g j)`. -/
theorem algebraMap_sum_mul_eq_mul
    {T F M T' F' ι : Type*} [CommSemiring T] [CommSemiring F] [Algebra T F]
    [Semiring M] [Algebra F M] [CommSemiring T'] [Semiring F'] [Algebra T' F']
    [Fintype ι] (b : Module.Basis ι F M)
    (ψ : T →+* T') (g : ι → T') (φ : M →+* F')
    (hφ_alg : ∀ x, φ (algebraMap F M (algebraMap T F x)) = algebraMap T' F' (ψ x))
    (hφ_b : ∀ j, φ (b j) = algebraMap T' F' (g j))
    (y : M) (s : T) (a : ι → T)
    (ha : ∀ j, algebraMap T F (a j) = s • b.repr y j) :
    algebraMap T' F' (∑ j, ψ (a j) * g j) = algebraMap T' F' (ψ s) * φ y := by
  rw [map_sum, ← b.sum_repr y, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have haj : algebraMap T F (a j) = algebraMap T F s * b.repr y j := by
    simpa only [Algebra.smul_def] using ha j
  rw [map_mul, ← hφ_alg (a j), haj, map_mul, map_mul, hφ_alg s, ← hφ_b j, mul_assoc,
    ← map_mul φ, ← Algebra.smul_def (b.repr y j) (b j)]

/-- Evaluating a linear form `b.constr F (algebraMap T F ∘ g)` after clearing denominators of
`b.repr y` by `s` yields `algebraMap T F (∑ j, a j * g j)`. -/
theorem algebraMap_mul_constr_eq_algebraMap_sum
    {T F M ι : Type*} [CommSemiring T] [CommSemiring F] [Algebra T F]
    [AddCommMonoid M] [Module F M] [Fintype ι] (b : Module.Basis ι F M) (g : ι → T)
    (y : M) (s : T) (a : ι → T)
    (ha : ∀ j, algebraMap T F (a j) = s • b.repr y j) :
    algebraMap T F s * b.constr F (fun j ↦ algebraMap T F (g j)) y =
      algebraMap T F (∑ j, a j * g j) := by
  conv_lhs => rw [← b.sum_repr y]
  rw [map_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, b.constr_basis, smul_eq_mul, ← mul_assoc,
    ← Algebra.smul_def s (b.repr y j), ← ha j, ← map_mul]

/-- The mirror image of `Module.Basis.repr_smul'`, for multiplication by a scalar on the right. -/
theorem repr_mul_algebraMap {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (b : Basis ι R A) (i : ι) (x : A) (r : R) :
    b.repr (x * algebraMap R A r) i = r * b.repr x i := by
  rw [← Algebra.commutes, ← Algebra.smul_def, map_smul, Finsupp.smul_apply, smul_eq_mul]

end Algebra

section SumCoord

/-- **Reassembling a vector from coordinates.** Expanding in bases `b` of `F` and `B` of `H`: if
the `c`th coordinate of a vector is the `c`th coordinate of `X` plus the matrix of `Z` applied to
`v`, the vector is `X + Z (∑ j, v j • b j)`. -/
theorem sum_coord_add_smul {R F H : Type*} [CommSemiring R] [AddCommMonoid F] [Module R F]
    [AddCommMonoid H] [Module R H] {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Basis ι R F)
    (B : Basis κ R H)
    (X : H) (Z : F →ₗ[R] H) (v : ι → R) :
    ∑ c, (B.coord c X + ∑ j, B.coord c (Z (b j)) * v j) • B c = X + Z (∑ j, v j • b j) := by
  simp only [add_smul, Finset.sum_add_distrib, Finset.sum_smul, map_sum, map_smul,
    Basis.coord_apply]
  congr 1
  · exact B.sum_repr X
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_comm _ (v j), mul_smul, ← Finset.smul_sum, B.sum_repr]

/-- A linear map applied to a combination of a finite basis, expanded in the same basis: the new
coefficients are those of `c` transformed by the matrix of `f` in `b`. -/
theorem map_sum_smul {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [Fintype ι]
    {F : Type*} [FunLike F M M] [LinearMapClass F R M M] (b : Basis ι R M) (f : F) (c : ι → R) :
    f (∑ i, c i • b i) = ∑ i, (∑ j, b.repr (f (b j)) i * c j) • b i := by
  simpa using (b.sum_coord_add_smul b 0 (f : M →ₗ[R] M) c).symm

end SumCoord

end Module.Basis
