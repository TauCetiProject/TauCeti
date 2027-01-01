/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Group.Pi.Finset
public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.Logic.Equiv.Pi
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Permutation
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Dimension.Pi
import TauCeti.LinearAlgebra.Submodule.Pi.Coordinate
import TauCeti.Logic.Equiv.Set

public import TauCeti.Data.Matrix.Basic

/-!
# Supports, splittings, determinants and coordinate separation for dependent products

For `s : Set ι`, the submodule `Submodule.pi sᶜ (fun _ ↦ ⊥)` of `∀ i, M i` consists of the families
vanishing outside `s`, the `Pi` analogue of `Finsupp.supported`; such submodules for disjoint
supports meet in `⊥`, the families vanishing on `s` and those vanishing off `s` are complementary,
a submodule of `ι → R` containing the standard basis vector at each coordinate where it does not
vanish is complemented by the families vanishing there, and over a finite index type these
coordinate subspaces are compatible with base change along a ring map. This file also records the
linear splitting of a dependent product along a predicate on the indices, the extension of a linear
automorphism of `κ → M` to `ι → M` along an injective map `κ → ι`, the linear splittings of a
`Fin (n + 1)`-indexed product into its initial segment and its last coordinate and of a
`Fin (m + n)`-indexed product into its two blocks, and the
determinant of a coordinatewise endomorphism of a finite dependent product, which is used in
finite-product norm calculations, and rank–nullity for a surjection onto a finite dependent
product.

Finally, distinct sums and differences of standard coordinate vectors can be separated at a
coordinate where their difference is regular. In two of these separations the critical case is
one family being the negative of the other, so that their difference is `2` times a vector of
`±1`s; those two assume `2` is regular, while separating two unordered sums needs no such
hypothesis. These elementary facts are useful for identifying root spaces from their coordinate
weights.

## Main results

* `Submodule.disjoint_pi_compl_bot_of_disjoint`: disjoint index sets give disjoint submodules of
  families vanishing outside them.
* `Submodule.isCompl_pi_bot_compl`: the families vanishing on `s` and those vanishing off `s`
  are complementary.
* `Submodule.isCompl_pi_univ_iff`: two products of submodules over all coordinates are
  complementary exactly when they are complementary at every coordinate.
* `Submodule.piEquivOfScalarAction`: when coordinate projections are scalar actions, every
  submodule of a finite product is the product of its coordinate submodules.
* `Submodule.piEquiv`: `Submodule.pi Set.univ p ≃ₗ ∀ i, p i`, the `Pi` analogue of
  `Submodule.prodEquiv`.
* `Submodule.finrank_pi_univ`: the dimension of `Submodule.pi Set.univ p` is the sum of the
  dimensions of the submodules `p i`.
* `Submodule.mem_iInf_comap_funLeft_prodMk`: `f` lies in the submodule of functions on `X × ι` cut
  out by `S` on each slice if and only if every `fun i ↦ f (x, i)` lies in `S`.
* `Submodule.finrank_iInf_comap_funLeft_prodMk`: the functions on `X × ι` whose slices all lie in
  a submodule `S` have dimension `card X * finrank S`.
* `Submodule.span_image_map_pi_bot`: over a finite index type, the families vanishing on `J` with
  coefficients in `S` are spanned by the coordinatewise images under a ring map `R →+* S` of
  those with coefficients in `R`.
* `Submodule.span_pi_eq_top`: over a finite index type, families of vectors of spanning
  submodules span the product.
* `Submodule.isCompl_pi_bot_of_single_mem`: a submodule of `ι → R` containing `Pi.single i 1` at
  every coordinate `i` where it does not vanish is complemented by the families vanishing there.
* `LinearEquiv.piCongrLeft_apply_apply` and `LinearEquiv.piCongrLeft_single`: reindexing the
  coordinates along `e` reads the coordinate at `e i` from `i`, and moves a one-point family to
  the image coordinate.
* `LinearEquiv.piCongrLeft_symm_apply` and `LinearEquiv.piCongrLeft_trans`: the inverse of
  reindexing reads coordinates through the reindexing, and reindexing along two equivalences in
  turn is reindexing along their composite.
* `LinearEquiv.piFinSnoc`: the linear splitting of a tuple of length `n + 1` into its initial `n`
  coordinates and its last one, with `Fin.snoc` as its inverse.
* `LinearEquiv.finTupleUncurry`: functions of a head and a tail of length `t` as functions of a
  tuple of length `t + 1`.
* `LinearEquiv.piFinAppend`: the linear splitting of a tuple of length `m + n` into its first `m`
  and its last `n` coordinates, with `Fin.append` as its inverse.
* `LinearEquiv.coprod_linearCombination_comp_piFinAppend`: under `LinearEquiv.piFinAppend`, the
  linear combination with concatenated coefficients `Fin.append x y` splits as the sum of those
  with coefficients `x` and `y`.
* `Fin.snoc_zero_eq_single`: the tuple of length `n + 1` with vanishing initial segment is the
  one-point family `Pi.single` at the last index.
* `LinearEquiv.piExtendOfInjective`: a linear automorphism of `κ → M` extended along an injective
  map `κ → ι` to `ι → M`, fixing the coordinates outside the range.
* `LinearEquiv.piEquivPiSubtypeProd`: `Equiv.piEquivPiSubtypeProd` as a linear equivalence,
  splitting `∀ i, M i` into the factors indexed by `p` and by `¬p`.
* `LinearEquiv.exists_pi_pos`: a finite product `∏ i, N (e i)` with `N 0` trivial is the product
  of its factors with positive exponent, indexed by `Fin m`.
* `LinearEquiv.piFinsetUnion`: `Equiv.piFinsetUnion` as a linear equivalence, gluing families on
  disjoint finite sets `s` and `t` into a family on `s ∪ t`.
* `LinearEquiv.piRestrictOfSubsingleton`: restricting a dependent product along an index-set
  inclusion `s ⊆ t` is a linear equivalence whenever all omitted factors are subsingletons.
* `LinearEquiv.conj_lsmul_eq_piMap`: conjugating by an `A`-linear equivalence onto a product
  turns the action of `a : A` into the coordinatewise action of `a` on the factors.
* `Algebra.lmul_pi`: multiplication by `x` on a product of algebras is the coordinatewise map
  `LinearMap.piMap` of multiplication by the coordinates of `x`.
* `LinearMap.compLeft_single`: applying a linear map coordinatewise to the one-point family
  `Pi.single i x` gives the one-point family `Pi.single i (f x)`.
* `LinearMap.map_single_one_one_eq_sub`: a linear map on `Fin 2 → K` takes `Pi.single 1 1` to
  the difference of its values at `1` and at `Pi.single 0 1`.
* `LinearMap.eq_fintypeLinearCombination_single`,
  `LinearMap.injective_iff_linearIndependent_single`: a linear map out of `ι → R`, for finite `ι`,
  is the linear combination of its values at the standard basis vectors, and it is injective exactly
  when those values are linearly independent.
* `LinearMap.toMatrix_piMap`: in product bases, `LinearMap.piMap f` is block diagonal, including
  when its component maps have different source and target modules.
* `LinearMap.det_piMap`: the determinant of a coordinatewise endomorphism `LinearMap.piMap f` of a
  finite dependent product is the product of the determinants of its components.
* `LinearMap.det_funLeft_perm`: permuting the coordinates of `ι → M` by `σ`, for a finite free
  module `M`, has determinant `sign σ ^ finrank M`.
* `Module.Basis.det_pi`: the determinant of a change between product bases is the product of the
  factor change-of-basis determinants.
* `TauCeti.finrank_linearMap_pi_eq_sum`: the finite rank of maps between finite dependent
  products is the sum of the ranks of the finite free component hom spaces.
* `TauCeti.finrank_pi_eq_finsum`: the finite rank of a dependent product over an arbitrary index
  type with only finitely many nontrivial finite free factors is the `finsum` of their ranks.
* `LinearMap.sum_finrank_add_finrank_ker_of_surjective`: rank–nullity for a surjection from a
  finite-dimensional space onto a finite dependent product, whose factors are then finite
  (`LinearMap.finite_of_surjective_pi`).
* `LinearMap.finrank_range_const`: over a nonempty index type, the constant tuples form a
  submodule of the same dimension as `M`.
* `TauCeti.exists_isRegular_single_sub_single_sub`: an ordered difference of standard coordinate
  vectors on two different coordinates and any other ordered difference differ regularly at some
  coordinate.
* `TauCeti.exists_isRegular_single_add_single_sub`: a sum of standard coordinate vectors on two
  different coordinates and a sum with a different unordered index pair differ regularly at some
  coordinate.
* `TauCeti.exists_isRegular_neg_single_add_single_sub_single_add_single`: a negative coordinate
  sum and a coordinate sum differ regularly at some coordinate.
* `TauCeti.coordEq`, `TauCeti.coordEq_eq_ker`, `TauCeti.mem_coordEq_iff`,
  `TauCeti.eq_or_eq_of_coordEq_eq`, and `TauCeti.injective_of_forall_proj_sub_proj_ne_zero`: the
  coordinate-equality hyperplane `{v | v a = v b}` and coordinate-difference injectivity.
* `TauCeti.piMatrixLinearEquiv`: the `R`-linear equivalence flattening a family of matrices
  `(i : ι) → Matrix (κ i) (μ i) α` to `(Σ i, κ i × μ i) → α`.
-/

/-- **A tuple with vanishing initial segment is a one-point family.**  Appending `x` to the zero
tuple of length `n` gives the family supported at the last index with value `x` there. -/
public theorem Fin.snoc_zero_eq_single {n : ℕ} {M : Fin (n + 1) → Type*} [∀ i, Zero (M i)]
    (x : M (Fin.last n)) :
    Fin.snoc (0 : (i : Fin n) → M i.castSucc) x = Pi.single (Fin.last n) x := by
  funext i
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp

namespace Submodule

/-- When every coordinate projection is a scalar action, every submodule splits into its
coordinate submodules. -/
public def piEquivOfScalarAction {R : Type*} [Semiring R] {ι : Type*} [Finite ι]
    [DecidableEq ι]
    (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0) :
    Submodule R (∀ k, X k) ≃ (∀ k, Submodule R (X k)) := by
  refine
    { toFun := fun N k ↦ N.comap (LinearMap.single R X k)
      invFun := fun N ↦ Submodule.pi Set.univ N
      left_inv := fun N ↦ (pi_comap_single_eq_iff N).2 ?_
      right_inv := fun N ↦ funext fun k ↦ comap_single_pi N (Set.mem_univ k) }
  intro x hx k
  obtain ⟨r, hr⟩ := h k
  have he : Pi.single k (x k) = r • x := by
    funext l
    rw [Pi.smul_apply, hr]
    by_cases hl : l = k
    · subst l
      simp
    · simp [hl]
  rw [he]
  exact N.smul_mem r hx

/-- The forward scalar-action splitting takes the preimage under each coordinate inclusion. -/
@[simp]
public theorem piEquivOfScalarAction_apply {R : Type*} [Semiring R] {ι : Type*} [Finite ι]
    [DecidableEq ι] (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (N : Submodule R (∀ k, X k)) (k : ι) :
    piEquivOfScalarAction X h N k = N.comap (LinearMap.single R X k) :=
  (rfl)

/-- The inverse of the scalar-action splitting forms the product submodule. -/
@[simp]
public theorem piEquivOfScalarAction_symm_apply {R : Type*} [Semiring R] {ι : Type*} [Finite ι]
    [DecidableEq ι] (X : ι → Type*) [∀ k, AddCommMonoid (X k)] [∀ k, Module R (X k)]
    (h : ∀ k, ∃ r : R, ∀ l (x : X l), r • x = if l = k then x else 0)
    (N : ∀ k, Submodule R (X k)) :
    (piEquivOfScalarAction X h).symm N = Submodule.pi Set.univ N :=
  (rfl)

/-- The product submodule `Submodule.pi Set.univ p` is linearly equivalent to the dependent product
`∀ i, p i`, the `Pi` analogue of `Submodule.prodEquiv`. -/
public def piEquiv {R ι : Type*} [Semiring R] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] (p : ∀ i, Submodule R (M i)) : pi Set.univ p ≃ₗ[R] ∀ i, p i :=
  { Equiv.Set.univPi fun i ↦ (p i : Set (M i)) with
    map_add' := fun _ _ ↦ rfl
    map_smul' := fun _ _ ↦ rfl }

/-- The `i`-th coordinate of `Submodule.piEquiv p x` coerces to `(x : ∀ i, M i) i`. -/
@[simp]
public theorem coe_piEquiv_apply {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : ∀ i, Submodule R (M i))
    (x : pi Set.univ p) (i : ι) : (piEquiv p x i : M i) = (x : ∀ i, M i) i :=
  (rfl)

/-- `(Submodule.piEquiv p).symm x` coerces to the function `fun i ↦ (x i : M i)`. -/
@[simp]
public theorem coe_piEquiv_symm_apply {R ι : Type*} [Semiring R] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : ∀ i, Submodule R (M i))
    (x : ∀ i, p i) : ((piEquiv p).symm x : ∀ i, M i) = fun i ↦ (x i : M i) :=
  (rfl)

/-- The dimension of the submodule of a finite product cut out by a submodule of each factor is
the sum of the dimensions of these submodules. -/
public theorem finrank_pi_univ {R ι : Type*} [Semiring R] [StrongRankCondition R] [Fintype ι]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (p : ∀ i, Submodule R (M i))
    [∀ i, Module.Free R (p i)] [∀ i, Module.Finite R (p i)] :
    Module.finrank R (pi Set.univ p) = ∑ i, Module.finrank R (p i) :=
  (piEquiv p).finrank_eq.trans (Module.finrank_pi_fintype R)

/-- A function on `X × ι` lies in `⨅ x, S.comap (LinearMap.funLeft R M (Prod.mk x))` if and only
if each of its slices `fun i ↦ f (x, i)` lies in `S`. -/
public theorem mem_iInf_comap_funLeft_prodMk {R M X ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {S : Submodule R (ι → M)} {f : X × ι → M} :
    f ∈ (⨅ x : X, S.comap (LinearMap.funLeft R M (Prod.mk x))) ↔
      ∀ x, (fun i ↦ f (x, i)) ∈ S := by
  simp only [mem_iInf, mem_comap, LinearMap.funLeft, LinearMap.coe_mk, AddHom.coe_mk,
    Function.comp_def]

/-- The functions on `X × ι` whose slices `fun i ↦ f (x, i)` all lie in `S` form a submodule of
dimension `card X * finrank S`. -/
public theorem finrank_iInf_comap_funLeft_prodMk {R M X ι : Type*} [Semiring R]
    [StrongRankCondition R] [AddCommMonoid M] [Module R M] [Fintype X] (S : Submodule R (ι → M))
    [Module.Free R S] :
    Module.finrank R ↥(⨅ x : X, S.comap (LinearMap.funLeft R M (Prod.mk x))) =
      Fintype.card X * Module.finrank R S := by
  have h : (⨅ x : X, S.comap (LinearMap.funLeft R M (Prod.mk x))) =
      (pi Set.univ fun _ : X ↦ S).comap (LinearEquiv.curry R M X ι).toLinearMap := by
    ext f
    have hf (x : X) : LinearEquiv.curry R M X ι f x = fun i ↦ f (x, i) := by ext; simp
    rw [mem_iInf_comap_funLeft_prodMk]
    simp only [mem_comap, LinearEquiv.coe_toLinearMap, mem_pi, Set.mem_univ, true_imp_iff, hf]
  rw [h, ((LinearEquiv.curry R M X ι).ofSubmodule' _).finrank_eq,
    (piEquiv fun _ : X ↦ S).finrank_eq, Module.finrank_fun_eq_nat_card_mul,
    Nat.card_eq_fintype_card]

/-- Disjoint index sets give disjoint submodules of the families vanishing outside them: a family
vanishing outside `s` and outside `t`, for `s` and `t` disjoint, is zero. -/
public theorem disjoint_pi_compl_bot_of_disjoint {R ι : Type*} {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {s t : Set ι} (h : Disjoint s t) :
    Disjoint (pi sᶜ fun i ↦ (⊥ : Submodule R (M i))) (pi tᶜ fun i ↦ (⊥ : Submodule R (M i))) :=
  disjoint_def.mpr fun f hs ht ↦ funext fun i ↦ by
    by_cases hi : i ∈ s
    · exact ht i (Set.disjoint_left.mp h hi)
    · exact hs i hi

/-- The families vanishing on `s` and those vanishing off `s` are complementary submodules: every
family is uniquely the sum of its restrictions by zero to `sᶜ` and to `s`. -/
public theorem isCompl_pi_bot_compl {R ι : Type*} {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (s : Set ι) :
    IsCompl (pi s fun i ↦ (⊥ : Submodule R (M i))) (pi sᶜ fun _ ↦ ⊥) := by
  classical
  refine ⟨by simpa using disjoint_pi_compl_bot_of_disjoint (R := R) (M := M) disjoint_compl_left,
    codisjoint_iff.2 (eq_top_iff.2 fun v _ ↦
      mem_sup.2 ⟨sᶜ.piecewise v 0, mem_pi.2 fun i hi ↦ ?_, s.piecewise v 0, mem_pi.2 fun i hi ↦ ?_,
        ?_⟩)⟩
  · simp [Set.piecewise_eq_of_notMem _ _ _ (Set.notMem_compl_iff.2 hi)]
  · simp [Set.piecewise_eq_of_notMem _ _ _ hi]
  · ext i
    by_cases hi : i ∈ s <;> simp [hi]

/-- Two products of submodules over all coordinates are complementary exactly when they are
complementary at every coordinate. -/
public theorem isCompl_pi_univ_iff {R ι : Type*} {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {p q : ∀ i, Submodule R (M i)} :
    IsCompl (pi Set.univ p) (pi Set.univ q) ↔ ∀ i, IsCompl (p i) (q i) := by
  classical
  simp only [isCompl_iff, disjoint_def, codisjoint_iff_exists_add_eq, mem_pi, Set.mem_univ,
    forall_const, forall_and]
  refine and_congr ⟨fun h i x hp hq ↦ ?_, fun h x hp hq ↦ funext fun i ↦ h i _ (hp i) (hq i)⟩
    ⟨fun h i x ↦ ?_, fun h x ↦ ?_⟩
  · -- `Pi.single i x` lies in both products.
    have hmem (r : ∀ i, Submodule R (M i)) (hr : x ∈ r i) (j : ι) : Pi.single i x j ∈ r j := by
      rcases eq_or_ne j i with rfl | hj <;> simp [*]
    simpa using congrFun (h (Pi.single i x) (hmem p hp) (hmem q hq)) i
  · obtain ⟨u, v, hu, hv, huv⟩ := h (Pi.single i x)
    exact ⟨u i, v i, hu i, hv i, by simpa using congrFun huv i⟩
  · choose u v hu hv huv using fun i ↦ h i (x i)
    exact ⟨u, v, hu, hv, funext huv⟩

/-- **Base change of a coordinate subspace.** For a ring map `f : R →+* S` and a finite index
type, the families in `ι → S` vanishing on `J` are the `S`-span of the coordinatewise images
under `f` of the families in `ι → R` vanishing on `J`: both are spanned by the `Pi.single i 1`
with `i ∉ J`. -/
public theorem span_image_map_pi_bot {R S ι : Type*} [Semiring R] [Semiring S] [Finite ι]
    (f : R →+* S) (J : Set ι) :
    span S ((fun (v : ι → R) i ↦ f (v i)) '' (pi J fun _ ↦ ⊥ : Submodule R (ι → R))) =
      pi J fun _ ↦ ⊥ := by
  classical
  have := Fintype.ofFinite ι
  refine le_antisymm (span_le.2 ?_) fun w hw ↦ ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact mem_pi.2 fun i hi ↦ by simp [(mem_bot _).1 ((mem_pi.1 hv) i hi)]
  · rw [pi_eq_sum_univ' w]
    refine sum_mem fun i _ ↦ ?_
    by_cases hi : i ∈ J
    · simp [(mem_bot _).1 ((mem_pi.1 hw) i hi)]
    · refine smul_mem _ _ (subset_span ⟨Pi.single i 1, mem_pi.2 fun j hj ↦ ?_, ?_⟩)
      · rw [mem_bot, Pi.single_eq_of_ne (by rintro rfl; exact hi hj)]
      · ext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]

/-- Over a finite index type, if each `M i` spans `V i` over `A`, then the families with every
coordinate in `M i` span `∀ i, V i` over `A`. -/
public theorem span_pi_eq_top {R A ι : Type*} [Semiring R] [Semiring A] [Finite ι] {V : ι → Type*}
    [∀ i, AddCommMonoid (V i)] [∀ i, Module R (V i)] [∀ i, Module A (V i)]
    {M : ∀ i, Submodule R (V i)} (h : ∀ i, span A (M i : Set (V i)) = ⊤) :
    span A (pi Set.univ M : Set (∀ i, V i)) = ⊤ := by
  classical
  rw [eq_top_iff, ← pi_top Set.univ, ← iSup_map_single]
  refine iSup_le fun i ↦ ?_
  rw [← h i, map_span, span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact subset_span (le_comap_single_pi M hx)

/-- **A coordinate complement.** If a submodule `W` of `ι → R` contains the standard basis vector
`Pi.single i 1` at every coordinate `i` on which some vector of `W` does not vanish, then `W` is
complemented by the families vanishing at all those coordinates. -/
public theorem isCompl_pi_bot_of_single_mem {R ι : Type*} [Semiring R] [Finite ι] [DecidableEq ι]
    {W : Submodule R (ι → R)} (hW : ∀ i, (∃ w ∈ W, w i ≠ 0) → Pi.single i 1 ∈ W) :
    IsCompl W (pi {i | ∃ w ∈ W, w i ≠ 0} fun _ ↦ ⊥) := by
  have := Fintype.ofFinite ι
  refine ⟨disjoint_def.mpr fun v hv hv' ↦ funext fun i ↦ by_contra fun h ↦
    h ((mem_bot R).mp (mem_pi.mp hv' i ⟨v, hv, h⟩)), ?_⟩
  rw [codisjoint_iff, eq_top_iff']
  intro v
  rw [← Finset.univ_sum_single v]
  refine sum_mem fun i _ ↦ ?_
  by_cases hi : ∃ w ∈ W, w i ≠ 0
  · rw [← mul_one (v i), ← smul_eq_mul, Pi.single_smul']
    exact mem_sup_left (W.smul_mem _ (hW i hi))
  · exact mem_sup_right <| mem_pi.mpr fun j hj ↦
      (mem_bot R).mpr (Pi.single_eq_of_ne (by rintro rfl; exact hi hj) _)

/-- **Infinitely many submodules.** For an infinite index type, `ι → R` has infinitely many
submodules over a nontrivial semiring `R`: the lines spanned by the coordinate vectors are
pairwise distinct. -/
public theorem infinite_pi_of_infinite {R ι : Type*} [Semiring R] [Nontrivial R] [Infinite ι] :
    Infinite (Submodule R (ι → R)) := by
  classical
  refine Infinite.of_injective (fun i => span R {Pi.single i (1 : R)}) fun i j h => ?_
  simp only at h
  by_contra hij
  have hmem : (Pi.single i (1 : R) : ι → R) ∈ span R {Pi.single j (1 : R)} := by
    rw [← h]
    exact subset_span rfl
  obtain ⟨a, ha⟩ := mem_span_singleton.mp hmem
  have := congrFun ha i
  simp [hij] at this

end Submodule

namespace LinearEquiv

/-- Forgetting the linear and additive structure of reindexing gives equivalence reindexing.
Use this bridge explicitly for additive subgroup maps: its additive coercion is not a simp
normal form. -/
public theorem coe_toAddEquiv_piCongrLeft (R : Type*) {ι ι' : Type*} [Semiring R]
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e : ι' ≃ ι) :
    ⇑(piCongrLeft R M e).toAddEquiv = Equiv.piCongrLeft M e :=
  (rfl)

/-- The coordinate of `piCongrLeft R M e f` at `e i` is the coordinate of `f` at `i`; this is
`Equiv.piCongrLeft_apply_apply` for the linear equivalence. -/
@[simp]
public theorem piCongrLeft_apply_apply {R ι ι' : Type*} [Semiring R] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e : ι' ≃ ι) (f : ∀ i, M (e i)) (i : ι') :
    piCongrLeft R M e f (e i) = f i :=
  Equiv.piCongrLeft_apply_apply (P := M) e f i

/-- The inverse of reindexing along `e` reads the coordinate at `i'` from `e i'`. -/
@[simp]
public theorem piCongrLeft_symm_apply {R ι ι' : Type*} [Semiring R] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e : ι' ≃ ι) (f : ∀ i, M i) (i' : ι') :
    (piCongrLeft R M e).symm f i' = f (e i') :=
  (rfl)

/-- Reindexing the coordinates along `e₁` and then along `e₂` is reindexing them along
`e₁.trans e₂`. -/
public theorem piCongrLeft_trans (R : Type*) {ι ι' ι'' : Type*} [Semiring R] (M : ι → Type*)
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e₁ : ι'' ≃ ι') (e₂ : ι' ≃ ι) :
    (piCongrLeft R (fun i' ↦ M (e₂ i')) e₁).trans (piCongrLeft R M e₂) =
      piCongrLeft R M (e₁.trans e₂) :=
  toEquiv_injective (Equiv.piCongrLeft_trans M e₁ e₂)

/-- Reindexing the coordinates along `e` moves a one-point family at `i` to the one-point family
at `e i`. -/
@[simp]
public theorem piCongrLeft_single {R ι ι' : Type*} [Semiring R] [DecidableEq ι] [DecidableEq ι']
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (e : ι' ≃ ι) (i : ι')
    (x : M (e i)) :
    piCongrLeft R M e (Pi.single i x) = Pi.single (e i) x := by
  funext j
  obtain ⟨l, rfl⟩ := e.surjective j
  rw [piCongrLeft_apply_apply]
  by_cases h : l = i
  · subst h
    simp
  · simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (e.injective.ne h)]

/-- A coordinatewise linear equivalence sends a one-point family to the one-point family
of its image in that coordinate. -/
@[simp]
public theorem piCongrRight_single {R ι : Type*} [Semiring R] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)]
    (e : ∀ i, M i ≃ₗ[R] N i) (i : ι) (x : M i) :
    piCongrRight e (Pi.single i x) = Pi.single i (e i x) := by
  funext j
  exact Pi.apply_single (fun i => e i) (fun _ => map_zero _) i x j

section FinSnoc

variable (R : Type*) [Semiring R] {n : ℕ} (M : Fin (n + 1) → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Splits a tuple of length `n + 1` into its initial `n` coordinates and its last one, with inverse
`Fin.snoc`. This is the inverse of `Fin.snocEquiv` as a `LinearEquiv`, with the factors swapped so
that the initial segment comes first, matching the argument order of `Fin.snoc`. -/
public def piFinSnoc :
    ((i : Fin (n + 1)) → M i) ≃ₗ[R] ((i : Fin n) → M i.castSucc) × M (Fin.last n) where
  toEquiv := (Fin.snocEquiv M).symm.trans (Equiv.prodComm _ _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
public theorem piFinSnoc_apply (v : (i : Fin (n + 1)) → M i) :
    piFinSnoc R M v = (Fin.init v, v (Fin.last n)) := by
  simp [piFinSnoc]

@[simp]
public theorem piFinSnoc_symm_apply (p : ((i : Fin n) → M i.castSucc) × M (Fin.last n)) :
    (piFinSnoc R M).symm p = Fin.snoc p.1 p.2 := by
  ext i
  simp [piFinSnoc]

end FinSnoc

section FinAppend

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M] (m n : ℕ)

/-- Splits a tuple of length `m + n` into its first `m` and its last `n` coordinates, with inverse
`Fin.append`. This is the inverse of `Fin.appendEquiv` as a `LinearEquiv`. -/
public def piFinAppend : (Fin (m + n) → M) ≃ₗ[R] (Fin m → M) × (Fin n → M) where
  toEquiv := (Fin.appendEquiv m n).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
public theorem piFinAppend_apply (v : Fin (m + n) → M) :
    piFinAppend R M m n v = (fun i ↦ v (Fin.castAdd n i), fun i ↦ v (Fin.natAdd m i)) :=
  (rfl)

@[simp]
public theorem piFinAppend_symm_apply (p : (Fin m → M) × (Fin n → M)) :
    (piFinAppend R M m n).symm p = Fin.append p.1 p.2 :=
  (rfl)

variable {R M m n} in
/-- Under the splitting `piFinAppend`, the linear combination with coefficients the concatenation
`Fin.append x y` is the sum of the linear combinations with coefficients `x` and `y`. -/
public theorem coprod_linearCombination_comp_piFinAppend (x : Fin m → M) (y : Fin n → M) :
    (Fintype.linearCombination R x).coprod (Fintype.linearCombination R y) ∘ₗ
        (piFinAppend R R m n).toLinearMap =
      Fintype.linearCombination R (Fin.append x y) :=
  LinearMap.ext fun v ↦ by simp [Fintype.linearCombination_apply, Fin.sum_univ_add]

end FinAppend

section ExtendOfInjective

variable {R M ι κ : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {f : κ → ι}

/-- Extends a linear automorphism `e` of `κ → M` along an injective map `f : κ → ι` to a linear
automorphism of `ι → M`, acting by `e` on the coordinates in the range of `f`
(`piExtendOfInjective_apply_apply`) and fixing the others (`piExtendOfInjective_apply_of_notMem`).
It splits `ι → M` as `(κ → M) × ((Set.range f)ᶜ → M)` along `Equiv.ofInjectiveSumCompl` and
applies `e` to the first factor. -/
public noncomputable def piExtendOfInjective (e : (κ → M) ≃ₗ[R] (κ → M)) (hf : f.Injective) :
    (ι → M) ≃ₗ[R] (ι → M) :=
  let L := funCongrLeft R M (Equiv.ofInjectiveSumCompl f hf) ≪≫ₗ sumArrowLequivProdArrow _ _ R M
  L ≪≫ₗ e.prodCongr (.refl R _) ≪≫ₗ L.symm

/-- The extension of `e` along `f` acts by `e` on the coordinates in the range of `f`. -/
@[simp]
public theorem piExtendOfInjective_apply_apply (e : (κ → M) ≃ₗ[R] (κ → M)) (hf : f.Injective)
    (x : ι → M) (k : κ) :
    e.piExtendOfInjective hf x (f k) = e (x ∘ f) k := by
  -- The first factor of the split of `x` is `x ∘ f`.
  have h : (sumArrowLequivProdArrow κ _ R M
      (LinearMap.funLeft R M (Equiv.ofInjectiveSumCompl f hf) x)).1 = x ∘ f := by
    ext k'
    simp [LinearMap.funLeft_apply]
  simp [piExtendOfInjective, funCongrLeft_apply, LinearMap.funLeft_apply, h]

/-- The extension of `e` along `f` fixes the coordinates outside the range of `f`. -/
@[simp]
public theorem piExtendOfInjective_apply_of_notMem (e : (κ → M) ≃ₗ[R] (κ → M))
    (hf : f.Injective) (x : ι → M) {i : ι} (hi : i ∉ Set.range f) :
    e.piExtendOfInjective hf x i = x i := by
  lift i to ↥(Set.range f)ᶜ using hi
  simp [piExtendOfInjective, funCongrLeft_apply, LinearMap.funLeft_apply]

/-- The inverse of the extension of `e` along `f` is the extension of `e.symm`. -/
@[simp]
public theorem piExtendOfInjective_symm (e : (κ → M) ≃ₗ[R] (κ → M)) (hf : f.Injective) :
    (e.piExtendOfInjective hf).symm = e.symm.piExtendOfInjective hf := by
  simp only [piExtendOfInjective, trans_symm, prodCongr_symm, symm_symm, refl_symm]
  exact (trans_assoc _ _ _).symm

end ExtendOfInjective

variable (R : Type*) {ι : Type*} [Semiring R] (p : ι → Prop) [DecidablePred p] (M : ι → Type*)
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Splits the indices of the module `∀ i, M i` along the predicate `p`. This is
`Equiv.piEquivPiSubtypeProd` as a `LinearEquiv`. -/
public def piEquivPiSubtypeProd :
    ((i : ι) → M i) ≃ₗ[R] ((i : {x : ι // p x}) → M i) × ((i : {x : ι // ¬p x}) → M i) where
  toEquiv := Equiv.piEquivPiSubtypeProd p M
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
public theorem piEquivPiSubtypeProd_apply (f : (i : ι) → M i) :
    piEquivPiSubtypeProd R p M f =
      (fun i : {x : ι // p x} ↦ f i, fun i : {x : ι // ¬p x} ↦ f i) := (rfl)

@[simp]
public theorem piEquivPiSubtypeProd_symm_apply
    (f : ((i : {x : ι // p x}) → M i) × ((i : {x : ι // ¬p x}) → M i)) (i : ι) :
    (piEquivPiSubtypeProd R p M).symm f i = if h : p i then f.1 ⟨i, h⟩ else f.2 ⟨i, h⟩ := (rfl)

/-- **Discarding trivial factors.** Let `N k` be modules indexed by `k : ℕ`, with `N 0` trivial.
For a finite family of exponents `e`, the product `∏ i, N (e i)` is the product `∏ j, N (e' j)` of
its factors with positive exponent, reindexed by `Fin m`: the `e' j` are the positive `e i`,
counted with multiplicity. -/
public theorem exists_pi_pos (N : ℕ → Type*) [∀ k, AddCommMonoid (N k)]
    [∀ k, Module R (N k)] [Subsingleton (N 0)] [Fintype ι] (e : ι → ℕ) :
    ∃ (m : ℕ) (e' : Fin m → ℕ), (∀ j, 0 < e' j) ∧
      Finset.univ.val.map e' = (Finset.univ.val.map e).filter (0 < ·) ∧
      Nonempty ((∀ i, N (e i)) ≃ₗ[R] ∀ j, N (e' j)) := by
  classical
  let s := {i : ι // 0 < e i}
  let σ := (Fintype.equivFin s).symm
  -- The factors with exponent `0` are trivial.
  have (i : {i : ι // ¬0 < e i}) : Unique (N (e i)) := by
    rw [Nat.eq_zero_of_not_pos i.property]
    exact _root_.uniqueOfSubsingleton 0
  refine ⟨Fintype.card s, fun j ↦ e (σ j), fun j ↦ (σ j).property, ?_,
    ⟨(LinearEquiv.piEquivPiSubtypeProd R (0 < e ·) fun i ↦ N (e i)).trans <|
      LinearEquiv.prodUnique.trans (LinearEquiv.piCongrLeft R (fun i : s ↦ N (e i)) σ).symm⟩⟩
  -- Both sides list `e i` over the `i` with `0 < e i`, the left one through the bijection `σ`.
  rw [Multiset.filter_map, ← Finset.filter_val, ← Finset.univ_val_map_subtypeVal,
    ← Multiset.map_univ_val_equiv σ]
  simp only [Multiset.map_map, Function.comp_def]

section FinsetUnion

variable [DecidableEq ι] {s t : Finset ι}

/-- Gluing a family on `s` and a family on `t` into a family on `s ∪ t`, for disjoint `s` and
`t`. This is `Equiv.piFinsetUnion` as a `LinearEquiv`; its inverse takes the restrictions to `s`
and to `t`. -/
public def piFinsetUnion (h : Disjoint s t) :
    ((∀ i : s, M i) × ∀ i : t, M i) ≃ₗ[R] ∀ i : (s ∪ t : Finset ι), M i where
  toEquiv := Equiv.piFinsetUnion M h
  map_add' x y := by simpa using map_add (AddEquiv.piFinsetUnion M h) x y
  map_smul' _ _ := Finset.restrict₂_union_ext (by simp) (by simp)

@[simp]
public theorem coe_piFinsetUnion (h : Disjoint s t) :
    ⇑(piFinsetUnion R M h) = Equiv.piFinsetUnion M h :=
  (rfl)

@[simp]
public theorem coe_piFinsetUnion_symm (h : Disjoint s t) :
    ⇑(piFinsetUnion R M h).symm = (Equiv.piFinsetUnion M h).symm :=
  (rfl)

end FinsetUnion

section RestrictOfSubsingleton

/-- Restricting a dependent product along an inclusion `s ⊆ t` of index sets is a linear
equivalence whenever every omitted factor `M i` (`i ∈ t`, `i ∉ s`) is subsingleton. -/
public noncomputable def piRestrictOfSubsingleton {s t : Set ι} (hst : s ⊆ t)
    (hsub : ∀ i ∈ t, i ∉ s → Subsingleton (M i)) :
    (∀ i : t, M i) ≃ₗ[R] (∀ i : s, M i) :=
  open scoped Classical in
  { toFun x i := x ⟨i.val, hst i.property⟩
    map_add' _ _ := rfl
    map_smul' _ _ := rfl
    invFun y i := if hi : i.val ∈ s then y ⟨i.val, hi⟩ else 0
    left_inv x := funext fun i ↦ by
      by_cases hi : i.val ∈ s
      · simp [hi]
      · have := hsub i.val i.property hi
        exact Subsingleton.elim _ _
    right_inv y := funext fun i ↦ by simp [i.property] }

@[simp]
public theorem piRestrictOfSubsingleton_apply {s t : Set ι} (hst : s ⊆ t)
    (hsub : ∀ i ∈ t, i ∉ s → Subsingleton (M i)) (x : ∀ i : t, M i) (i : s) :
    piRestrictOfSubsingleton R M hst hsub x i = x ⟨i.val, hst i.property⟩ :=
  (rfl)

@[simp]
public theorem piRestrictOfSubsingleton_symm_apply_of_mem {s t : Set ι} (hst : s ⊆ t)
    (hsub : ∀ i ∈ t, i ∉ s → Subsingleton (M i)) (y : ∀ i : s, M i) (i : t) (hi : i.val ∈ s) :
    (piRestrictOfSubsingleton R M hst hsub).symm y i = y ⟨i.val, hi⟩ := by
  simp [piRestrictOfSubsingleton, hi]

@[simp]
public theorem piRestrictOfSubsingleton_symm_apply_of_notMem {s t : Set ι} (hst : s ⊆ t)
    (hsub : ∀ i ∈ t, i ∉ s → Subsingleton (M i)) (y : ∀ i : s, M i) (i : t) (hi : i.val ∉ s) :
    (piRestrictOfSubsingleton R M hst hsub).symm y i = 0 := by
  simp [piRestrictOfSubsingleton, hi]

end RestrictOfSubsingleton

/-- **An equivalence onto a product diagonalizes the action of scalars.** Conjugating by an
`A`-linear equivalence `e : M ≃ₗ[A] ∀ i, N i`, viewed over `R`, turns the action of `a : A` on `M`
into the coordinatewise action `LinearMap.piMap` of `a` on the factors. -/
public theorem conj_lsmul_eq_piMap {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M] {ι : Type*} {N : ι → Type*}
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] [∀ i, Module A (N i)]
    [∀ i, IsScalarTower R A (N i)] (e : M ≃ₗ[A] ∀ i, N i) (a : A) :
    (e.restrictScalars R).conj (Algebra.lsmul R R M a) =
      LinearMap.piMap fun i => Algebra.lsmul R R (N i) a := by
  refine LinearMap.ext fun y => funext fun x => ?_
  simp [LinearEquiv.conj_apply]

end LinearEquiv

/-- Multiplication by `x` on a product of algebras acts coordinatewise: it is
`LinearMap.piMap` of multiplication by the coordinates of `x`. -/
public theorem Algebra.lmul_pi {R ι : Type*} [CommSemiring R] {A : ι → Type*}
    [∀ i, Semiring (A i)] [∀ i, Algebra R (A i)] (x : ∀ i, A i) :
    lmul R (∀ i, A i) x = LinearMap.piMap fun i ↦ lmul R (A i) (x i) := by
  ext
  simp

namespace LinearMap

/-- Applying a linear map coordinatewise to the one-point family `Pi.single i x` gives the
one-point family `Pi.single i (f x)`. -/
@[simp]
public theorem compLeft_single {R M M₂ ι : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid M₂] [Module R M] [Module R M₂] [DecidableEq ι] (f : M →ₗ[R] M₂) (i : ι)
    (x : M) : f.compLeft ι (Pi.single i x) = Pi.single i (f x) :=
  funext (Pi.apply_single (fun _ ↦ f) (fun _ ↦ map_zero f) i x)

/-- In the product bases `Pi.basis b` and `Pi.basis c`, the coordinatewise linear map
`LinearMap.piMap f` has the block-diagonal matrix whose blocks are the matrices of the `f i`.
The source and target modules, and hence the row and column index types of each block, may
differ. -/
public theorem toMatrix_piMap {R ι : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    {M N : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (N i)] [∀ i, Module R (N i)] {κ κ' : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    [∀ i, Finite (κ' i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : ∀ i, Module.Basis (κ' i) R (N i))
    (f : ∀ i, M i →ₗ[R] N i) :
    toMatrix (Pi.basis b) (Pi.basis c) (piMap f) =
      Matrix.blockDiagonal' fun i ↦ toMatrix (b i) (c i) (f i) := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp only [toMatrix_apply', Pi.basis_apply, Matrix.blockDiagonal'_apply]
  split_ifs with h
  · subst h
    simp
  · simp [h]

/-- The determinant of the coordinatewise endomorphism `LinearMap.piMap f` of a finite dependent
product of finite free modules is the product of the determinants of the `f i`. This is the
dependent-family version of Mathlib's `LinearMap.det_pi`. -/
@[simp]
public theorem det_piMap {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (f : ∀ i, M i →ₗ[R] M i) :
    (piMap f).det = ∏ i, (f i).det := by
  classical
  let b (i : ι) := Module.Free.chooseBasis R (M i)
  rw [← det_toMatrix (Pi.basis b), toMatrix_piMap b b, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦ det_toMatrix (b i) (f i)

/-- **Permuting coordinates.** The map `u ↦ u ∘ σ` on `ι → M`, for a permutation `σ` of a finite
type `ι` and a finite free module `M`, has determinant `sign σ ^ finrank M`. -/
public theorem det_funLeft_perm {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] [Fintype ι] [DecidableEq ι] (σ : Equiv.Perm ι) :
    (funLeft R M σ).det = (Equiv.Perm.sign σ : R) ^ Module.finrank R M := by
  classical
  nontriviality R
  let b := Module.Free.chooseBasis R M
  let κ := Module.Free.ChooseBasisIndex R M
  -- Coordinates `(ι → M) ≃ (ι × κ → R)`, in which `funLeft σ` permutes the first coordinate.
  let E : (ι → M) ≃ₗ[R] (ι × κ → R) :=
    (LinearEquiv.piCongrRight fun _ : ι => b.equivFun).trans (LinearEquiv.curry R R ι κ).symm
  let τ : Equiv.Perm (ι × κ) := Equiv.prodCongrLeft fun _ : κ => σ
  have hconj : E.conj (funLeft R M σ) = Matrix.toLin' (τ.permMatrix R) := by
    refine LinearMap.ext fun u => funext fun ⟨i, j⟩ => ?_
    simp [E, τ, LinearEquiv.conj_apply, funLeft_apply, Matrix.permMatrix_mulVec,
      Finsupp.single_apply]
  rw [← det_conj' _ E, hconj, Matrix.toLin'_apply', Matrix.det_mulVecLin, Matrix.det_permutation]
  simp [τ, κ, Equiv.Perm.sign_prodCongrLeft, Module.finrank_eq_card_chooseBasisIndex]

/-- Every factor of a product that is the image of a finite module under a linear map is finite:
it is the image of that module under the composite with the projection. -/
public theorem finite_of_surjective_pi {R M ι : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] [Module.Finite R M] {Q : ι → Type*} [∀ i, AddCommMonoid (Q i)]
    [∀ i, Module R (Q i)] (Φ : M →ₗ[R] (i : ι) → Q i) (hΦ : Function.Surjective Φ) (i : ι) :
    Module.Finite R (Q i) := by
  classical
  exact Module.Finite.of_surjective ((proj i).comp Φ) fun y ↦
    (hΦ (Pi.single i y)).imp fun z hz ↦ by simp [hz]

/-- **Rank–nullity onto a finite product**: for a surjective linear map `Φ` from a
finite-dimensional space onto a finite product, the dimensions of the factors add up, with the
dimension of the kernel of `Φ`, to the dimension of the source. -/
public theorem sum_finrank_add_finrank_ker_of_surjective {K M ι : Type*} [DivisionRing K]
    [Fintype ι] [AddCommGroup M] [Module K M] [FiniteDimensional K M] {Q : ι → Type*}
    [∀ i, AddCommGroup (Q i)] [∀ i, Module K (Q i)] (Φ : M →ₗ[K] (i : ι) → Q i)
    (hΦ : Function.Surjective Φ) :
    ∑ i, Module.finrank K (Q i) + Module.finrank K (ker Φ) = Module.finrank K M := by
  have := finite_of_surjective_pi Φ hΦ
  rw [← Module.finrank_pi_fintype, ← finrank_top K, ← range_eq_top.2 hΦ]
  exact finrank_range_add_finrank_ker Φ

/-- Over a nonempty index type, the constant tuples in `ι → M` form a submodule of the same
dimension as `M`. -/
public theorem finrank_range_const (R M ι : Type*) [Semiring R] [AddCommMonoid M] [Module R M]
    [Nonempty ι] :
    Module.finrank R (range (LinearMap.const : M →ₗ[R] ι → M)) = Module.finrank R M :=
  finrank_range_of_inj (Function.const_injective (α := ι) (β := M))

/-- For a linear map `A` on `Fin 2 → K`, the value at `Pi.single 1 1` is the difference of the
values at `1` and at `Pi.single 0 1`, since `1 = Pi.single 0 1 + Pi.single 1 1`. -/
public theorem map_single_one_one_eq_sub {K V : Type*} [Semiring K] [AddCommGroup V] [Module K V]
    (A : (Fin 2 → K) →ₗ[K] V) : A (Pi.single 1 1) = A 1 - A (Pi.single 0 1) := by
  rw [eq_sub_iff_add_eq, ← map_add, add_comm]
  congr 1
  simpa [Fin.sum_univ_two] using Finset.univ_sum_single (1 : Fin 2 → K)

section Columns

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]

/-- A linear map out of `ι → R`, for finite `ι`, is the linear combination of its values at the
standard basis vectors `Pi.single i 1`. -/
public theorem eq_fintypeLinearCombination_single [Fintype ι] (f : (ι → R) →ₗ[R] M) :
    f = Fintype.linearCombination R fun i ↦ f (Pi.single i 1) :=
  (Pi.basisFun R ι).ext fun i ↦ by simp

/-- A linear map out of `ι → R`, for finite `ι`, is injective exactly when its values at the
standard basis vectors `Pi.single i 1` are linearly independent. -/
public theorem injective_iff_linearIndependent_single [Finite ι] (f : (ι → R) →ₗ[R] M) :
    Function.Injective f ↔ LinearIndependent R fun i ↦ f (Pi.single i 1) := by
  have := Fintype.ofFinite ι
  rw [linearIndependent_iff_injective_fintypeLinearCombination,
    ← eq_fintypeLinearCombination_single]

end Columns

end LinearMap

namespace Module.Basis

/-- The determinant, in a product basis of a finite dependent product, of a family of vectors each
concentrated in one factor, `Pi.single i (v i l)`, is the product of the determinants of the
families `v i` in the factor bases. -/
public theorem det_pi_single {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {M : ι → Type*} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)] (b : ∀ i, Basis (κ i) R (M i))
    (v : ∀ i, κ i → M i) :
    (Pi.basis b).det (fun x : Σ i, κ i ↦ Pi.single x.fst (v x.fst x.snd)) =
      ∏ i, (b i).det (v i) := by
  have he : (Pi.basis b).toMatrix (fun x : Σ i, κ i ↦ Pi.single x.fst (v x.fst x.snd)) =
      Matrix.blockDiagonal' fun i ↦ (b i).toMatrix (v i) := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    simp only [Basis.toMatrix_apply, Pi.basis_repr, Matrix.blockDiagonal'_apply]
    split_ifs with h
    · subst h
      simp
    · simp [Pi.single_eq_of_ne h]
  simp only [Basis.det_apply, he, Matrix.det_blockDiagonal']

/-- The determinant of a change between product bases of a finite dependent product is the
product of the factor change-of-basis determinants. This is the dependent-family version of
`Module.Basis.det_prod`. -/
public theorem det_pi {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (b b' : ∀ i, Basis (κ i) R (M i)) :
    (Pi.basis b).det (Pi.basis b') = ∏ i, (b i).det (b' i) := by
  rw [← det_pi_single b fun i ↦ b' i]
  exact congrArg _ (funext (Pi.basis_apply b'))

end Module.Basis

namespace TauCeti

/-- The finite rank of maps between two finite dependent products is the sum of the ranks
of the component hom spaces, provided those hom spaces are finite free. The scalar semiring
`R` need only act on the target modules, commuting with their `A`-actions; no algebra structure
on `A` is required.

The underlying Hom-space decompositions are Mathlib's `LinearMap.lsum` and
`LinearEquiv.linearMapPi`. -/
public theorem finrank_linearMap_pi_eq_sum {R A ι κ : Type*} [Semiring R] [StrongRankCondition R]
    [Semiring A] [Fintype ι] [Fintype κ] (S : ι → Type*) (T : κ → Type*)
    [∀ i, AddCommMonoid (S i)] [∀ i, Module A (S i)]
    [∀ j, AddCommMonoid (T j)] [∀ j, Module R (T j)] [∀ j, Module A (T j)]
    [∀ j, SMulCommClass A R (T j)] [∀ i j, Module.Free R (S i →ₗ[A] T j)]
    [∀ i j, Module.Finite R (S i →ₗ[A] T j)] :
    Module.finrank R (((i : ι) → S i) →ₗ[A] ((j : κ) → T j)) =
      ∑ i, ∑ j, Module.finrank R (S i →ₗ[A] T j) := by
  classical
  let _ (i : ι) : Module.Free R (S i →ₗ[A] ((j : κ) → T j)) :=
    Module.Free.of_equiv (LinearEquiv.linearMapPi (R := A) (M₂ := S i) (φ := T) R)
  let _ (i : ι) : Module.Finite R (S i →ₗ[A] ((j : κ) → T j)) :=
    Module.Finite.equiv (LinearEquiv.linearMapPi (R := A) (M₂ := S i) (φ := T) R)
  rw [← (LinearMap.lsum A S R).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← (LinearEquiv.linearMapPi (R := A) (M₂ := S i) (φ := T) R).finrank_eq,
      Module.finrank_pi_fintype]

/-- The finite rank of a dependent product whose factors are finite free and only finitely many
of them nontrivial is the sum of the ranks of the factors. The index type may be infinite; this
extends `Module.finrank_pi_fintype`, the trivial factors contributing nothing. -/
public theorem finrank_pi_eq_finsum {R ι : Type*} [Semiring R] [StrongRankCondition R]
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Module.Free R (M i)]
    [∀ i, Module.Finite R (M i)] (h : {i | Nontrivial (M i)}.Finite) :
    Module.finrank R ((i : ι) → M i) = ∑ᶠ i, Module.finrank R (M i) := by
  classical
  have (i : {x // x ∉ h.toFinset}) : Subsingleton (M i) :=
    not_nontrivial_iff_subsingleton.mp (by simpa using i.property)
  rw [(LinearEquiv.piEquivPiSubtypeProd R (· ∈ h.toFinset) M).finrank_eq, Module.finrank_prod,
    Module.finrank_zero_of_subsingleton (M := (i : {x // x ∉ h.toFinset}) → M i), add_zero,
    Module.finrank_pi_fintype,
    Finset.sum_coe_sort h.toFinset fun i ↦ Module.finrank R (M i)]
  refine (finsum_eq_sum_of_support_subset _ fun i hi ↦ ?_).symm
  simpa using Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hi)

variable {K ι : Type*} [Ring K] [DecidableEq ι]

/-- If `i ≠ j` and the index pair `(a, b)` differs from `(i, j)`, then the ordered differences of
standard coordinate vectors `eₐ - e_b` and `eᵢ - eⱼ` differ by a regular scalar at some
coordinate, provided `2` is regular. -/
public theorem exists_isRegular_single_sub_single_sub (h2 : IsRegular (2 : K))
    {i j : ι} (hij : i ≠ j) (a b : ι) (hne : ¬(a = i ∧ b = j)) :
    ∃ k, IsRegular
      ((Pi.single a 1 - Pi.single b 1 - (Pi.single i 1 - Pi.single j 1) : ι → K) k) := by
  have h1 : IsRegular (-1 : K) := isUnit_neg_one.isRegular
  by_cases hab : a = b
  · exact ⟨i, by simpa [hab, hij] using h1⟩
  by_cases hai : a = i
  · have hbj : b ≠ j := fun h ↦ hne ⟨hai, h⟩
    exact ⟨b, by simpa [hai, hbj] using h1⟩
  refine ⟨a, ?_⟩
  by_cases haj : a = j
  · subst a
    simpa [hab, hai, hij, one_add_one_eq_two] using h2
  · simpa [hab, hai, haj] using isRegular_one

/-- If `i ≠ j` and the unordered index pair `{a, b}` differs from `{i, j}`, then the sums of
standard coordinate vectors `eₐ + e_b` and `eᵢ + eⱼ` differ by a regular scalar at some
coordinate. -/
public theorem exists_isRegular_single_add_single_sub {i j : ι} (hij : i ≠ j) (a b : ι)
    (hne : ¬((a = i ∧ b = j) ∨ (a = j ∧ b = i))) :
    ∃ k, IsRegular
      ((Pi.single a 1 + Pi.single b 1 - (Pi.single i 1 + Pi.single j 1) : ι → K) k) := by
  have h1 : IsRegular (1 : K) := isRegular_one
  by_cases hab : a = b
  · subst b
    by_cases hai : a = i
    · exact ⟨i, by simpa [hai, hij] using h1⟩
    by_cases haj : a = j
    · exact ⟨j, by simpa [haj, hij] using h1⟩
    exact ⟨i, by simpa [hai, hij] using (isUnit_neg_one.isRegular : IsRegular (-1 : K))⟩
  by_cases hai : a = i
  · have hbi : b ≠ i := fun h ↦ hab (hai.trans h.symm)
    have hbj : b ≠ j := fun h ↦ hne (.inl ⟨hai, h⟩)
    exact ⟨b, by simpa [hab, hbi, hbj] using h1⟩
  by_cases haj : a = j
  · have hbi : b ≠ i := fun h ↦ hne (.inr ⟨haj, h⟩)
    have hbj : b ≠ j := fun h ↦ hab (haj.trans h.symm)
    exact ⟨b, by simpa [hab, hbi, hbj] using h1⟩
  exact ⟨a, by simpa [hab, hai, haj] using h1⟩

/-- The negative sum of standard coordinate vectors `-(eₐ + e_b)` and the sum `eᵢ + eⱼ` differ by
a regular scalar at some coordinate, provided `2` is regular. -/
public theorem exists_isRegular_neg_single_add_single_sub_single_add_single
    (h2 : IsRegular (2 : K)) (i j a b : ι) :
    ∃ k, IsRegular
      ((-(Pi.single a 1 + Pi.single b 1) - (Pi.single i 1 + Pi.single j 1) : ι → K) k) := by
  have h1 : IsRegular (-1 : K) := isUnit_neg_one.isRegular
  have hneg2 : IsRegular (-(2 : K)) := by simpa using h1.mul h2
  rcases eq_or_ne i j with rfl | hij
  · by_cases hai : a = i <;> by_cases hbi : b = i
    · have h4 : IsRegular (-(2 : K) * 2) := hneg2.mul h2
      exact ⟨i, by convert h4 using 1; norm_num [hai, hbi]⟩
    · exact ⟨b, by simpa [hai, hbi, Ne.symm hbi] using h1⟩
    · by_cases hab : b = a
      · exact ⟨a, by convert hneg2 using 1; norm_num [hab, hai]⟩
      · exact ⟨a, by simpa [hai, hab, Ne.symm hai, Ne.symm hab] using h1⟩
    · by_cases hab : b = a
      · exact ⟨a, by convert hneg2 using 1; norm_num [hab, hai]⟩
      · exact ⟨a, by simpa [hai, hab, Ne.symm hai, Ne.symm hab] using h1⟩
  by_cases hai : a = i <;> by_cases hbi : b = i
  · subst a b
    exact ⟨j, by simpa [hij] using h1⟩
  · exact ⟨i, by convert hneg2 using 1; norm_num [hai, hbi, hij]⟩
  · exact ⟨i, by convert hneg2 using 1; norm_num [hai, hbi, hij]⟩
  · exact ⟨i, by simpa [hai, hbi, hij] using h1⟩

section MatrixCoordinates

variable (R : Type*) [Semiring R] {ι : Type*} (κ μ : ι → Type*) (α : Type*)
  [AddCommMonoid α] [Module R α]

/-- Flatten a family of matrices `(i : ι) → Matrix (κ i) (μ i) α` to a single coordinate tuple
indexed by `Σ i, κ i × μ i`, as an `R`-linear equivalence. -/
public def piMatrixLinearEquiv :
    ((i : ι) → Matrix (κ i) (μ i) α) ≃ₗ[R] ((p : Σ i, κ i × μ i) → α) :=
  (LinearEquiv.piCongrRight fun i ↦
      (TauCeti.curryMatrixLinearEquiv R (κ i) (μ i)).symm).trans
    (LinearEquiv.piCurry R fun (_ : ι) (_ : κ _ × μ _) ↦ α).symm

@[simp]
public theorem piMatrixLinearEquiv_apply (A : (i : ι) → Matrix (κ i) (μ i) α)
    (p : Σ i, κ i × μ i) :
    piMatrixLinearEquiv R κ μ α A p = A p.1 p.2.1 p.2.2 := by
  simp [piMatrixLinearEquiv, Sigma.uncurry, Function.uncurry]

@[simp]
public theorem piMatrixLinearEquiv_symm_apply (a : (p : Σ i, κ i × μ i) → α)
    (i : ι) (j : κ i) (k : μ i) :
    (piMatrixLinearEquiv R κ μ α).symm a i j k = a ⟨i, j, k⟩ := by
  simp [piMatrixLinearEquiv, Sigma.curry]

end MatrixCoordinates

section CoordEq

/-- The coordinate-equality hyperplane `{v : ι → R | v a = v b}`. -/
public def coordEq (R : Type*) [Ring R] {ι : Type*} (a b : ι) : Submodule R (ι → R) :=
  LinearMap.ker ((LinearMap.proj a : (ι → R) →ₗ[R] R) - LinearMap.proj b)

/-- `coordEq R a b` is the kernel of the coordinate-difference functional `proj a - proj b`. -/
public theorem coordEq_eq_ker (R : Type*) [Ring R] {ι : Type*} (a b : ι) :
    coordEq R a b = LinearMap.ker ((LinearMap.proj a : (ι → R) →ₗ[R] R) - LinearMap.proj b) :=
  (rfl)

@[simp]
public theorem mem_coordEq_iff {R ι : Type*} [Ring R] (a b : ι) (v : ι → R) :
    v ∈ coordEq R a b ↔ v a = v b := by
  simp [coordEq, sub_eq_zero]

/-- If `coordEq R a b = coordEq R c d` with `c ≠ d`, then `c` is `a` or `b`. -/
public theorem eq_or_eq_of_coordEq_eq {R ι : Type*} [Ring R] [Nontrivial R] {a b c d : ι}
    (hcd : c ≠ d) (heq : coordEq R a b = coordEq R c d) : c = a ∨ c = b := by
  classical
  by_contra! hneither
  have hmem : Pi.single c (1 : R) ∈ coordEq R a b := by
    rw [mem_coordEq_iff, Pi.single_eq_of_ne hneither.1.symm, Pi.single_eq_of_ne hneither.2.symm]
  rw [heq, mem_coordEq_iff, Pi.single_eq_same, Pi.single_eq_of_ne hcd.symm] at hmem
  exact one_ne_zero hmem

/-- A vector on which every coordinate-difference map `proj a - proj b` (`a ≠ b`) is nonzero is
injective. -/
public theorem injective_of_forall_proj_sub_proj_ne_zero {R ι M : Type*} [Semiring R]
    [AddCommGroup M] [Module R M] {p : ι → M}
    (hp : ∀ a b : ι, a ≠ b →
      ((LinearMap.proj a : (ι → M) →ₗ[R] M) - (LinearMap.proj b : (ι → M) →ₗ[R] M)) p ≠ 0) :
    Function.Injective p := fun a b hab => by
  by_contra hne
  exact hp a b hne (by simp [hab])

end CoordEq

end TauCeti

namespace LinearEquiv

public section

section IcoSplit

variable (R V : Type*) [Semiring R] [AddCommMonoid V] [Module R V]
variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] {a b c : α}

/-- For `a ≤ b ≤ c` in a locally finite linear order, the linear equivalence splitting a function
on `Finset.Ico a c` into its restrictions to `Finset.Ico a b` and `Finset.Ico b c`. -/
def piIcoSplit (hab : a ≤ b) (hbc : b ≤ c) :
    (Finset.Ico a c → V) ≃ₗ[R] (Finset.Ico a b → V) × (Finset.Ico b c → V) :=
  (LinearEquiv.funCongrLeft R V
    (Finset.equivOfEq (Finset.Ico_union_Ico_eq_Ico hab hbc))).trans
      (LinearEquiv.piFinsetUnion R (fun _ ↦ V)
        (Finset.Ico_disjoint_Ico_consecutive a b c)).symm

/-- The first component restricts to the bottom interval. -/
@[simp]
theorem piIcoSplit_apply_fst (hab : a ≤ b) (hbc : b ≤ c)
    (f : Finset.Ico a c → V) (k : Finset.Ico a b) :
    (piIcoSplit R V hab hbc f).1 k =
      f ⟨k, Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp k.property).1, (Finset.mem_Ico.mp k.property).2.trans_le hbc⟩⟩ :=
  (rfl)

/-- The second component restricts to the top interval. -/
@[simp]
theorem piIcoSplit_apply_snd (hab : a ≤ b) (hbc : b ≤ c)
    (f : Finset.Ico a c → V) (k : Finset.Ico b c) :
    (piIcoSplit R V hab hbc f).2 k =
      f ⟨k, Finset.mem_Ico.mpr
        ⟨hab.trans (Finset.mem_Ico.mp k.property).1, (Finset.mem_Ico.mp k.property).2⟩⟩ := (rfl)

/-- The inverse of `piIcoSplit` glues two functions: it uses the first on points `< b` and the
second on the others. -/
@[simp]
theorem piIcoSplit_symm_apply (hab : a ≤ b) (hbc : b ≤ c)
    (f : (Finset.Ico a b → V) × (Finset.Ico b c → V)) (k : Finset.Ico a c) :
    (piIcoSplit R V hab hbc).symm f k =
      if hk : (k : α) < b then
        f.1 ⟨k, Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.property).1, hk⟩⟩
      else f.2 ⟨k, Finset.mem_Ico.mpr ⟨not_lt.mp hk, (Finset.mem_Ico.mp k.property).2⟩⟩ := by
  split_ifs with hk
  · have h := congrFun (congrArg Prod.fst ((piIcoSplit R V hab hbc).apply_symm_apply f))
      ⟨(k : α), Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp k.property).1, hk⟩⟩
    simpa only [piIcoSplit_apply_fst] using h
  · have h := congrFun (congrArg Prod.snd ((piIcoSplit R V hab hbc).apply_symm_apply f))
      ⟨(k : α), Finset.mem_Ico.mpr ⟨not_lt.mp hk, (Finset.mem_Ico.mp k.property).2⟩⟩
    simpa only [piIcoSplit_apply_snd] using h

end IcoSplit

end

variable {R : Type*} [Semiring R]

variable (R) in
/-- Uncurry along the splitting of a tuple into its head and tail. -/
public def finTupleUncurry (J N : Type*) [AddCommMonoid N] [Module R N] (t : ℕ) :
    (J → (Fin t → J) → N) ≃ₗ[R] ((Fin (t + 1) → J) → N) :=
  (LinearEquiv.curry R N J (Fin t → J)).symm ≪≫ₗ
    LinearEquiv.funCongrLeft R N (Fin.consEquiv (fun _ : Fin (t + 1) ↦ J)).symm

/-- The uncurried function evaluates at the head and the tail of the tuple. -/
@[simp]
public theorem finTupleUncurry_apply {N J : Type*} [AddCommMonoid N] [Module R N]
    {t : ℕ} (f : J → (Fin t → J) → N) (w : Fin (t + 1) → J) :
    finTupleUncurry R J N t f w = f (w 0) (Fin.tail w) := (rfl)

/-- The inverse splitting evaluates at the tuple built from its head and tail. -/
@[simp]
public theorem finTupleUncurry_symm_apply {N J : Type*} [AddCommMonoid N] [Module R N]
    {t : ℕ} (g : (Fin (t + 1) → J) → N) (j : J) (w : Fin t → J) :
    (finTupleUncurry R J N t).symm g j w = g (Fin.cons j w) := (rfl)

end LinearEquiv
