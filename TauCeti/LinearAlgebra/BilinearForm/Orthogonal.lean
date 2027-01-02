/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.DirectSum.Component
import TauCeti.Algebra.DirectSum.HomogeneousExtend
import TauCeti.LinearAlgebra.BilinearForm.LinearIndependent
import TauCeti.LinearAlgebra.Dual.Basic
import TauCeti.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.SesquilinearForm.Orthogonal

/-!
# Orthogonal complements of bilinear forms

This file records facts about the orthogonal complement `LinearMap.BilinForm.orthogonal`
that Mathlib lacks. Adjoining a vector `x` whose self-pairing is a non-zero-divisor dividing all
its pairings (over a field: a non-isotropic vector) to an orthogonal basis of the orthogonal
complement of `x` gives an orthogonal basis of the whole module, for a reflexive form; this is the
inductive step of every diagonalization argument, over a field as over a valuation ring.
Over a field in which `2` is invertible, a prescribed anisotropic vector or orthogonal pair
extends to an orthogonal basis; no regularity of the ambient form is needed. Three mutually
orthogonal anisotropic vectors also supply anisotropic vectors in the intersections of
orthogonal complements used to compare bases.
Adjoining an orthogonal vector whose self-pairing is a right non-zero-divisor to a left-separating
subspace of a reflexive bilinear space produces a nondegenerate restriction; this is the
structural step used when a Cartan--Dieudonne argument enlarges a fixed subspace.

## Main results

* `LinearMap.BilinForm.restrict_separatingRight_iff_disjoint_orthogonal`: a restriction is
  right-separating exactly when the submodule meets its orthogonal complement in zero.
* `LinearMap.BilinForm.iSupIndep_of_restrict_separatingRight`: pairwise orthogonal submodules on
  which the form is right-separating are independent.
* `LinearMap.BilinForm.eq_bot_of_le_orthogonal` and
  `LinearMap.BilinForm.sSupIndep_of_pairwise_le_orthogonal`: for an anisotropic form, a
  self-orthogonal submodule is zero and pairwise orthogonal submodules are independent.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_span`: the spans of two mutually orthogonal sets of
  vectors are orthogonal.
* `LinearMap.BilinForm.mem_orthogonal_span_pair_iff`: orthogonality to the span of two vectors.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_biSup_of_forall`: if each member of a family of
  submodules is orthogonal to each member of another family, then so are their sums.
* `LinearMap.BilinForm.apply_eq_zero_of_mem_biSup`: in a pairwise orthogonal family, the sums over
  disjoint sets of indices are orthogonal.
* `LinearMap.BilinForm.apply_decompose_left_eq_apply_decompose_right`: the projections of a
  pairwise orthogonal decomposition are self-adjoint for the form.
* `LinearMap.BilinForm.Nondegenerate.restrict_of_orthogonal`: a nondegenerate form restricts to a
  nondegenerate form on each summand of a pairwise orthogonal decomposition.
* `LinearMap.BilinForm.apply_sum_sum`: the self-pairing of a sum over a finset is the sum of
  the self-pairings when the vectors are pairwise orthogonal on that finset.
  `LinearMap.BilinForm.iIsOrtho.apply_sum_sum` gives the full sum for an orthogonal family.
* `LinearMap.BilinForm.iIsOrtho.apply_self_eq_sum_support_sq` computes self-pairings over the
  nonzero coordinates of an orthogonal basis; `LinearMap.BilinForm.iIsOrtho.apply_self_pos`
  deduces positivity from positive diagonal entries.
* `LinearMap.BilinForm.iIsOrtho.isSymm`: a form with an orthogonal basis is symmetric.
* `LinearMap.BilinForm.iIsOrtho.apply_eq_zero_of_mem_span_image_fiber`: the spans of the members
  of an orthogonal family in distinct fibers of a map are orthogonal.
* `LinearMap.BilinForm.iIsOrtho_sigma`: orthogonal families in pairwise orthogonal submodules
  together form an orthogonal family.
* `LinearMap.BilinForm.exists_linearEquiv_of_mulVec_injective`: in a module with cancellative
  addition, pairings that recover the coefficients of a finite family split its span off from
  a submodule they annihilate.
* `LinearMap.BilinForm.equivalent_of_isInternal`: orthogonal internal direct sums of isometric
  forms are isometric.
* `LinearMap.BilinForm.exists_forall_restrict_eq_of_isInternal`: forms on the summands of an
  internal direct sum are the restrictions of a form for which the summands are orthogonal.
* `LinearMap.BilinForm.map_subtype_ker_restrict_eq_inf_orthogonal`: the radical of the
  restriction of a reflexive form to `W` is `W ⊓ W^⊥`.
* `LinearMap.BilinForm.IsRefl.polar_toQuadraticMap_eq_zero_of_mem_orthogonal`: for a reflexive
  form, `W` and `W^⊥` are orthogonal for the polar of the associated quadratic map.
* `LinearMap.BilinForm.mem_map_subtype_ker_restrict_iff`,
  `LinearMap.BilinForm.map_subtype_ker_restrict_sup` and
  `LinearMap.BilinForm.finrank_ker_restrict_sup`: the kernel of a restricted form, and its
  invariance under adjoining an orthogonal summand on which the form is left-separating; this is
  the nullity half of the finite reduction for the Morse index theorem, whose index half is
  `LinearMap.BilinForm.negativeIndexOn_sup_eq_left`.
* `LinearMap.BilinForm.IsRefl.exists_orthogonal_basis_of_orthogonal_span_singleton`: an
  orthogonal basis of `x^⊥` extends by `x` to an orthogonal basis of the whole space.
* `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_apply_zero_eq` and
  `LinearMap.BilinForm.IsSymm.exists_orthogonal_basis_apply_zero_one_eq`: extend a prescribed
  anisotropic vector or orthogonal pair to an orthogonal basis.
* `LinearMap.BilinForm.exists_apply_self_ne_zero_isOrtho_pair`: find an anisotropic vector
  orthogonal to a given vector and to one member of an anisotropic orthogonal triple.
* `LinearMap.BilinForm.restrict_nondegenerate_sup_span_singleton`: adjoining an orthogonal vector
  to a left-separating subspace produces a nondegenerate restriction.
* `LinearMap.BilinForm.isCompl_orthogonal_of_flip_restrict_bijective`: a perfect flipped
  restriction splits a bilinear module over a commutative ring.
* `LinearMap.BilinForm.isCompl_orthogonal_of_restrict_bijective`: a perfect symmetric
  restriction splits a bilinear module over a commutative ring.
* `LinearMap.BilinForm.map_dualAnnihilator_toPerfPair_symm`: identify a dual annihilator with
  the orthogonal complement under a reflexive perfect pairing.
* `LinearMap.BilinForm.map_dualAnnihilator_flip_toPerfPair_symm`: the same through the flipped
  pairing, for any perfect pairing.
* `LinearMap.BilinForm.IsRefl.isInternal_orthogonal_finCons`: adjoin an orthogonal summand
  to an internal orthogonal decomposition of its complement.
* `LinearMap.BilinForm.isPerfPair_restrict_of_isCompl_orthogonal`: a perfect pairing remains
  perfect on any submodule complementary to its orthogonal complement, without symmetry or
  reflexivity.
* `LinearMap.BilinForm.isPerfPair_restrict_orthogonal`: a perfect pairing is also perfect on the
  orthogonal complement of such a submodule.
* `LinearMap.BilinForm.nondegenerate_restrict_orthogonal_of_sup_eq_top` and
  `LinearMap.BilinForm.orthogonal_orthogonal_of_sup_eq_top`: for a reflexive right-separating form,
  if a submodule and its orthogonal complement span the ambient module, the complement is
  nondegenerate and taking the orthogonal complement twice recovers the submodule.
* `LinearMap.BilinForm.restrict_orthogonal_nondegenerate_iff`: for a nondegenerate reflexive form
  in finite dimension, a subspace and its orthogonal complement are nondegenerate together.
* `LinearMap.BilinForm.isCompl_orthogonal_of_anisotropic`: for a reflexive anisotropic form in
  finite dimension, every subspace is complemented by its orthogonal complement.
* `LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_dvd`: a vector whose self-pairing is
  a non-zero-divisor dividing all its pairings splits off.
* `LinearMap.BilinForm.isCompl_span_singleton_orthogonal_of_isUnit`: a vector with unit
  self-pairing splits off.
* `LinearMap.BilinForm.eq_of_apply_eq_of_forall_ker_orthogonal`: for an anisotropic form, a vector
  of a submodule orthogonal to the kernel of a linear map on it is determined by its image.
* `LinearMap.BilinForm.IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors`: two vectors whose
  value under an alternating form is a non-zero-divisor are linearly independent.
* `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal_of_dvd`: a pair `e, f` whose value
  `B e f` is a non-zero-divisor dividing every `B e u` and `B f u` spans an orthogonal direct
  summand.
* `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal_of_isUnit`: the span of a pair with
  unit pairing splits off orthogonally over a commutative ring.
* `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal`: a hyperbolic pair of an alternating
  form spans a complement of its orthogonal complement over a commutative ring.
* `LinearMap.BilinForm.IsAlt.finrank_orthogonal_span_pair_add_two`: over a field, two vectors
  with `B e f ≠ 0` under an alternating form span a subspace whose orthogonal complement has
  codimension two.
* `LinearMap.BilinForm.restrict_nondegenerate_iff_disjoint_orthogonal`: for a reflexive form, a
  restriction is nondegenerate exactly when the submodule meets its orthogonal complement in zero,
  in any dimension.
* `LinearMap.BilinForm.IsRefl.orthogonal_eq_ker_of_sup_eq_top`: a submodule spanning the ambient
  module together with the kernel of a reflexive form has orthogonal complement equal to the kernel.
* `LinearMap.BilinForm.IsRefl.nondegenerate_restrict_of_isCompl_ker`: a reflexive form is
  nondegenerate on every complement of its kernel.
* `LinearMap.IsRefl.apply_add_add_of_mem`: a reflexive form splits on `W + W^⊥`.
* `LinearMap.BilinForm.finrank_le_finrank_add_finrank_orthogonal` and
  `LinearMap.BilinForm.finrank_le_two_mul_finrank_of_orthogonal_le`: dimension lower bounds for
  orthogonal complements of an arbitrary bilinear form.
* `LinearMap.BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal`: a totally isotropic subspace
  of a nondegenerate bilinear space has at most half the ambient dimension.
* `LinearMap.BilinForm.isTorsionFree_quotient_orthogonal`: the quotient by an orthogonal
  complement is torsion-free over a commutative ring.
* `LinearMap.two_mul_finrank_le_finrank_of_apply_eq_zero_of_injective`: the same bound for a
  subspace on which an injective bilinear map with values in a line vanishes.
* `LinearMap.mem_of_apply_eq_zero_of_two_mul_finrank_eq`: such a subspace of exactly half the
  dimension is its own orthogonal.

## References

* J.-P. Serre, *A Course in Arithmetic*, Chapter IV, §1.3 (orthogonal bases).
-/

public section

namespace LinearMap.BilinForm

variable {K V : Type*} [CommSemiring K] [AddCommMonoid V] [Module K V]

/-- An isotropic vector belongs to the orthogonal complement of its span. -/
theorem self_mem_orthogonal_span_singleton (B : LinearMap.BilinForm K V) {δ : V}
    (h0 : B δ δ = 0) : δ ∈ B.orthogonal (K ∙ δ) := by
  apply mem_orthogonal_iff.mpr
  intro z hz
  obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hz
  simp [h0]

/-- A vector orthogonal to the span of a family is orthogonal to each generator. -/
theorem orthogonal_span_range_le_orthogonal_span_singleton (B : LinearMap.BilinForm K V)
    {ι : Type*} (f : ι → V) (i : ι) :
    B.orthogonal (Submodule.span K (Set.range f)) ≤ B.orthogonal (K ∙ f i) :=
  B.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (Submodule.subset_span ⟨i, rfl⟩))

/-- The restriction of a bilinear form to a submodule is right-separating exactly when the
submodule meets its orthogonal complement only in zero. No reflexivity is needed. -/
theorem restrict_separatingRight_iff_disjoint_orthogonal {B : LinearMap.BilinForm K V}
    {W : Submodule K V} :
    (B.restrict W).SeparatingRight ↔ Disjoint W (B.orthogonal W) := by
  simp only [LinearMap.SeparatingRight, Subtype.forall, restrict_apply, LinearMap.domRestrict_apply,
    Submodule.mk_eq_zero, Submodule.disjoint_def, mem_orthogonal_iff]

/-- For a reflexive form, the restriction to a submodule is nondegenerate exactly when the
submodule meets its orthogonal complement only in zero. Unlike
`LinearMap.BilinForm.restrict_nondegenerate_iff_isCompl_orthogonal`, this needs no
finite-dimensionality, and holds over an arbitrary commutative semiring. -/
theorem restrict_nondegenerate_iff_disjoint_orthogonal {B : LinearMap.BilinForm K V}
    (hB : B.IsRefl) {W : Submodule K V} :
    (B.restrict W).Nondegenerate ↔ Disjoint W (B.orthogonal W) := by
  refine ⟨fun h ↦ restrict_separatingRight_iff_disjoint_orthogonal.mp h.2, fun h ↦ ?_⟩
  have hR := restrict_separatingRight_iff_disjoint_orthogonal.mpr h
  refine ⟨fun x hx ↦ hR x fun y ↦ ?_, hR⟩
  rw [restrict_apply, LinearMap.domRestrict_apply, hB.eq_iff]
  simpa only [restrict_apply, LinearMap.domRestrict_apply] using hx y

/-- A family of pairwise orthogonal submodules, on each of which the form is right-separating, is
independent. -/
theorem iSupIndep_of_restrict_separatingRight (B : LinearMap.BilinForm K V) {ι : Type*}
    {N : ι → Submodule K V} (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0)
    (hN : ∀ i, (B.restrict (N i)).SeparatingRight) : iSupIndep N := by
  refine fun i ↦ Submodule.disjoint_def.mpr fun x hxi hx ↦ ?_
  have hle : ⨆ (j) (_ : j ≠ i), N j ≤ B.orthogonal (N i) :=
    iSup₂_le fun j hj y hy z hz ↦ hO i j (Ne.symm hj) z hz y hy
  exact congrArg Subtype.val (hN i ⟨x, hxi⟩ fun z ↦ hle hx z z.property)

/-- For an anisotropic form, a submodule orthogonal to itself is zero. -/
theorem eq_bot_of_le_orthogonal {B : LinearMap.BilinForm K V}
    (hani : B.toQuadraticMap.Anisotropic) {N : Submodule K V} (h : N ≤ B.orthogonal N) : N = ⊥ :=
  (Submodule.eq_bot_iff _).mpr fun x hx ↦ hani x (by simpa using h hx x hx)

/-- For an anisotropic form, a set of pairwise orthogonal submodules is independent. -/
theorem sSupIndep_of_pairwise_le_orthogonal {B : LinearMap.BilinForm K V}
    (hani : B.toQuadraticMap.Anisotropic) {S : Set (Submodule K V)}
    (hS : S.Pairwise fun N N' ↦ N ≤ B.orthogonal N') : sSupIndep S := by
  rw [sSupIndep_iff]
  refine B.iSupIndep_of_restrict_separatingRight (fun i j hij x hx y hy ↦ ?_) fun i y hy ↦ ?_
  · exact hS j.property i.property (fun h ↦ hij (Subtype.ext h.symm)) hy x hx
  · exact Subtype.ext <| hani y (by simpa using hy y)

/-- Vectors in the spans of two sets of mutually orthogonal vectors are orthogonal. -/
theorem apply_eq_zero_of_mem_span {B : LinearMap.BilinForm K V} {s t : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ t, B x y = 0) {x y : V} (hx : x ∈ Submodule.span K s)
    (hy : y ∈ Submodule.span K t) : B x y = 0 :=
  (Submodule.span_le.mpr fun y hy ↦ Submodule.mem_orthogonalBilin_span.mpr fun x hx ↦
    h x hx y hy : Submodule.span K t ≤ (Submodule.span K s).orthogonalBilin B) hy x hx

/-- Orthogonality to a cyclic submodule can be tested on its generator. -/
theorem mem_orthogonal_span_singleton_iff {B : LinearMap.BilinForm K V} {x u : V} :
    u ∈ B.orthogonal (Submodule.span K {x}) ↔ B x u = 0 := by
  simp [orthogonal, Submodule.mem_orthogonalBilin_span]

/-- A vector is orthogonal to the span of `x` and `y` exactly when it is orthogonal to `x` and to
`y`. -/
theorem mem_orthogonal_span_pair_iff {B : LinearMap.BilinForm K V} {x y u : V} :
    u ∈ B.orthogonal (Submodule.span K {x, y}) ↔ B x u = 0 ∧ B y u = 0 := by
  simp [orthogonal, Submodule.mem_orthogonalBilin_span]

/-- Orthogonality to the span of a family can be tested on its generators. -/
theorem mem_orthogonal_span_range_iff {ι : Type*} {B : LinearMap.BilinForm K V}
    {f : ι → V} {u : V} :
    u ∈ B.orthogonal (Submodule.span K (Set.range f)) ↔ ∀ i, B (f i) u = 0 := by
  rw [orthogonal, Submodule.mem_orthogonalBilin_span, Set.forall_mem_range]

/-- Let `N` and `P` be two families of submodules, and let `p` and `q` select indices of them. If
each selected member of `N` is orthogonal to each selected member of `P`, then the sum of the
selected members of `N` is orthogonal to that of the selected members of `P`. -/
theorem apply_eq_zero_of_mem_biSup_of_forall (B : LinearMap.BilinForm K V) {ι κ : Sort*}
    {N : ι → Submodule K V} {P : κ → Submodule K V} {p : ι → Prop} {q : κ → Prop}
    (h : ∀ i, p i → ∀ j, q j → ∀ x ∈ N i, ∀ y ∈ P j, B x y = 0) {x y : V}
    (hx : x ∈ ⨆ i, ⨆ _ : p i, N i) (hy : y ∈ ⨆ j, ⨆ _ : q j, P j) : B x y = 0 := by
  have hle : ⨆ j, ⨆ _ : q j, P j ≤ B.orthogonal (⨆ i, ⨆ _ : p i, N i) := by
    simp only [orthogonal, Submodule.orthogonalBilin_iSup, le_iInf_iff, iSup_le_iff]
    exact fun i hi j hj y hy ↦ Submodule.mem_orthogonalBilin.mpr fun x hx ↦ h i hi j hj x hx y hy
  exact mem_orthogonal_iff.mp (hle hy) x hx

/-- In a family of pairwise orthogonal submodules, the sums of the members indexed by two disjoint
sets are orthogonal. -/
theorem apply_eq_zero_of_mem_biSup (B : LinearMap.BilinForm K V) {ι : Type*}
    {N : ι → Submodule K V} (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0)
    {s t : Set ι} (hst : Disjoint s t) {x y : V} (hx : x ∈ ⨆ i ∈ s, N i)
    (hy : y ∈ ⨆ j ∈ t, N j) : B x y = 0 :=
  B.apply_eq_zero_of_mem_biSup_of_forall (fun i hi j hj ↦ hO i j (hst.ne_of_mem hi hj)) hx hy

/-- In a pairwise orthogonal decomposition, projecting either argument to the same summand gives
the same pairing. -/
theorem apply_decompose_left_eq_apply_decompose_right (B : LinearMap.BilinForm K V) {ι : Type*}
    [DecidableEq ι] (N : ι → Submodule K V) [DirectSum.Decomposition N]
    (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) (i : ι) (x y : V) :
    B (DirectSum.decompose N x i) y = B x (DirectSum.decompose N y i) := by
  have h : B.compLeft (TauCeti.homogeneousComponent N i) =
      B.compRight (TauCeti.homogeneousComponent N i) := by
    apply DirectSum.decompose_lhom_ext₂ N N
    intro j k a ha b hb
    have component {l : ι} {z : V} (hz : z ∈ N l) :
        TauCeti.homogeneousComponent N i z = if l = i then z else 0 := by
      simpa only [TauCeti.homogeneousComponent_apply, TauCeti.homogeneousProj_apply] using
        TauCeti.coe_homogeneousProj_apply_of_mem (η := i) N hz
    rw [compLeft_apply, compRight_apply, component ha, component hb]
    split_ifs with hj hk hk
    · rfl
    · simp [hO j k (fun h => hk (h.symm.trans hj)) a ha b hb]
    · simp [hO j k (fun h => hj (h.trans hk)) a ha b hb]
    · simp
  simpa only [compLeft_apply, compRight_apply, TauCeti.homogeneousComponent_apply] using
    congrArg (fun C : LinearMap.BilinForm K V => C x y) h

/-- A nondegenerate bilinear form remains nondegenerate on each summand of a pairwise orthogonal
decomposition. -/
theorem Nondegenerate.restrict_of_orthogonal {B : LinearMap.BilinForm K V} (hB : B.Nondegenerate)
    {ι : Type*} [DecidableEq ι] (N : ι → Submodule K V) [DirectSum.Decomposition N]
    (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) (i : ι) :
    (B.restrict (N i)).Nondegenerate := by
  constructor <;> intro x hx <;> apply Subtype.ext
  · refine hB.1 x fun y ↦ ?_
    have h := B.apply_decompose_left_eq_apply_decompose_right N hO i x y
    rw [DirectSum.decompose_of_mem_same N x.property] at h
    exact h.trans (hx (DirectSum.decompose N y i))
  · refine hB.2 x fun y ↦ ?_
    have h := B.apply_decompose_left_eq_apply_decompose_right N hO i y x
    rw [DirectSum.decompose_of_mem_same N x.property] at h
    exact h.symm.trans (hx (DirectSum.decompose N y i))

/-- Adjoining a submodule `S` to one member `N k` of a pairwise orthogonal family of submodules of
the orthogonal complement of `S` keeps the family pairwise orthogonal. -/
theorem apply_eq_zero_update_sup {B : LinearMap.BilinForm K V} (hB : B.IsRefl) {ι : Type*}
    [DecidableEq ι] {S : Submodule K V} {N : ι → Submodule K V} (hN : ∀ i, N i ≤ B.orthogonal S)
    (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) (k : ι) :
    ∀ i j, i ≠ j → ∀ x ∈ Function.update N k (S ⊔ N k) i,
      ∀ y ∈ Function.update N k (S ⊔ N k) j, B x y = 0 := by
  have hSN {s : V} (hs : s ∈ S) {i : ι} {y : V} (hy : y ∈ N i) : B s y = 0 :=
    mem_orthogonal_iff.mp (hN i hy) s hs
  intro i j hij x hx y hy
  by_cases hi : i = k <;> by_cases hj : j = k
  · exact absurd (hi.trans hj.symm) hij
  · subst hi
    rw [Function.update_self] at hx
    rw [Function.update_of_ne hj] at hy
    obtain ⟨s, hs, x', hx', rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, LinearMap.add_apply, hSN hs hy, hO _ j hij x' hx' y hy, add_zero]
  · subst hj
    rw [Function.update_of_ne hi] at hx
    rw [Function.update_self] at hy
    obtain ⟨s, hs, y', hy', rfl⟩ := Submodule.mem_sup.mp hy
    rw [map_add, hB.eq_zero (hSN hs hx), hO i _ hij x hx y' hy', add_zero]
  · rw [Function.update_of_ne hi] at hx
    rw [Function.update_of_ne hj] at hy
    exact hO i j hij x hx y hy

/-- The self-pairing of the sum of a finite family of pairwise orthogonal vectors is the sum of
their self-pairings. -/
theorem apply_sum_sum (B : LinearMap.BilinForm K V) {ι : Type*} {s : Finset ι} {v : ι → V}
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → B (v i) (v j) = 0) :
    B (∑ i ∈ s, v i) (∑ i ∈ s, v i) = ∑ i ∈ s, B (v i) (v i) := by
  classical
  simp only [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i hi ↦
    Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ hv j hj i hi hji

/-- The self-pairing of the sum of a finite orthogonal family is the sum of the self-pairings. -/
theorem iIsOrtho.apply_sum_sum {B : LinearMap.BilinForm K V} {ι : Type*} [Fintype ι]
    {v : ι → V} (hv : B.iIsOrtho v) : B (∑ i, v i) (∑ i, v i) = ∑ i, B (v i) (v i) :=
  B.apply_sum_sum fun i _ j _ hij ↦ iIsOrtho_def.mp hv i j hij

/-- In an orthogonal basis, a self-pairing is the sum over the nonzero coordinates of their
squares weighted by the diagonal entries. -/
theorem iIsOrtho.apply_self_eq_sum_support_sq {B : LinearMap.BilinForm K V} {ι : Type*}
    {b : Module.Basis ι K V} (hb : B.iIsOrtho b) (v : V) :
    B v v = (b.repr v).sum (fun i a ↦ a ^ 2 * B (b i) (b i)) := by
  have hscaled := LinearMap.IsOrthoᵢ.smul hb (fun i ↦ b.repr v i)
  have hv : (∑ i ∈ (b.repr v).support, b.repr v i • b i) = v := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr v
  calc
    B v v = B (∑ i ∈ (b.repr v).support, b.repr v i • b i)
        (∑ i ∈ (b.repr v).support, b.repr v i • b i) := by rw [hv]
    _ = ∑ i ∈ (b.repr v).support, B (b.repr v i • b i) (b.repr v i • b i) :=
      B.apply_sum_sum fun i _ j _ hij ↦ iIsOrtho_def.mp hscaled i j hij
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pow_two, mul_assoc]

/-- In a finite orthogonal basis, a self-pairing is the sum of squared coordinates
weighted by the diagonal entries. -/
theorem iIsOrtho.apply_self_eq_sum_sq {B : LinearMap.BilinForm K V} {ι : Type*} [Fintype ι]
    {b : Module.Basis ι K V} (hb : B.iIsOrtho b) (v : V) :
    B v v = ∑ i, (b.repr v i) ^ 2 * B (b i) (b i) := by
  rw [hb.apply_self_eq_sum_support_sq, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]

/-- A bilinear form with positive diagonal entries in an orthogonal basis is
positive on every nonzero vector. -/
theorem iIsOrtho.apply_self_pos {R M ι : Type*} [CommSemiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] [AddCommMonoid M] [Module R M]
    {B : LinearMap.BilinForm R M} {b : Module.Basis ι R M} (hb : B.iIsOrtho b)
    (hdiag : ∀ i, 0 < B (b i) (b i)) {v : M} (hv : v ≠ 0) : 0 < B v v := by
  rw [hb.apply_self_eq_sum_support_sq]
  exact Finsupp.sum_pos (fun i hi ↦ mul_pos (sq_pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    (hdiag i)) (b.repr.map_ne_zero_iff.mpr hv)

/-- A form admitting an orthogonal basis is symmetric. -/
theorem iIsOrtho.isSymm {B : LinearMap.BilinForm K V} {ι : Type*} {b : Module.Basis ι K V}
    (hb : B.iIsOrtho b) : B.IsSymm := by
  refine (isSymm_iff_basis b).2 fun i j ↦ ?_
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · rw [iIsOrtho_def.mp hb i j hij, iIsOrtho_def.mp hb j i hij.symm]

/-- For an orthogonal family `v`, the spans of its members in distinct fibers of a map `w` are
orthogonal. -/
theorem iIsOrtho.apply_eq_zero_of_mem_span_image_fiber {B : LinearMap.BilinForm K V} {ι κ : Type*}
    {v : ι → V} (hv : B.iIsOrtho v) {w : ι → κ} {c c' : κ} (hc : c ≠ c') {x y : V}
    (hx : x ∈ Submodule.span K (v '' {i | w i = c}))
    (hy : y ∈ Submodule.span K (v '' {i | w i = c'})) : B x y = 0 :=
  apply_eq_zero_of_mem_span (s := v '' {i | w i = c}) (t := v '' {i | w i = c'}) (by
    rintro _ ⟨i, hi, rfl⟩ _ ⟨j, hj, rfl⟩
    exact hv fun hij ↦ hc (hi.symm.trans (hij ▸ hj))) hx hy

/-- Orthogonal families in pairwise orthogonal submodules together form an orthogonal family: if
each `x i` is orthogonal for the restriction of `B` to `N i`, and `B` vanishes on `N i × N i'`
for `i ≠ i'`, then the family of the vectors `x i j`, indexed by the pairs `⟨i, j⟩`, is
orthogonal. -/
theorem iIsOrtho_sigma {B : LinearMap.BilinForm K V} {ι : Type*} {κ : ι → Type*}
    {N : ι → Submodule K V} {x : ∀ i, κ i → N i} (hx : ∀ i, (B.restrict (N i)).iIsOrtho (x i))
    (hN : ∀ i i', i ≠ i' → ∀ y ∈ N i, ∀ z ∈ N i', B y z = 0) :
    B.iIsOrtho fun a : Σ i, κ i ↦ (x a.1 a.2 : V) := by
  refine iIsOrtho_def.mpr fun ⟨i, j⟩ ⟨i', j'⟩ hne ↦ ?_
  by_cases hii : i = i'
  · subst hii
    exact iIsOrtho_def.mp (hx i) j j' fun h ↦ hne (by rw [h])
  · exact hN i i' hii _ (x i j).prop _ (x i' j').prop

/-- Suppose addition in `V` is cancellative. Let the pairings of a finite family `v` with test
vectors `u` give a matrix `G` whose multiplication on column vectors is injective. If each
`B (u i)` vanishes on `T`, every element of `span (range v) ⊔ T` has unique coordinates along
`v` and a unique remainder in `T`.

In particular, one can take `u = v` over a commutative ring when the Gram determinant is a
non-zero-divisor. The submodule `T` need not be free or finitely generated. -/
theorem exists_linearEquiv_of_mulVec_injective [IsLeftCancelAdd V] (B : LinearMap.BilinForm K V)
    {ι κ : Type*} [Fintype ι] {u : κ → V} {v : ι → V} {G : Matrix κ ι K}
    (hG : ∀ i j, B (u i) (v j) = G i j) (hinjG : Function.Injective G.mulVec)
    {T P : Submodule K V} (hut : ∀ i, ∀ x ∈ T, B (u i) x = 0)
    (hP : P = Submodule.span K (Set.range v) ⊔ T) :
    ∃ e : ((ι → K) × ↥T) ≃ₗ[K] ↥P,
      ∀ z, (e z).val = Fintype.linearCombination K v z.1 + z.2.val := by
  let f := Fintype.linearCombination K v
  have hf : LinearMap.range f = Submodule.span K (Set.range v) := Fintype.range_linearCombination ..
  have hinj : Function.Injective (f.coprod T.subtype) := by
    rintro ⟨x, t⟩ ⟨y, s⟩ he
    simp only [LinearMap.coprod_apply, Submodule.subtype_apply] at he
    have hpair (i : κ) (w : ι → K) : B (u i) (f w) = G.mulVec w i := by
      simp [f, Fintype.linearCombination_apply, hG, Matrix.mulVec_apply_eq_sum, mul_comm]
    have hxy : x = y := hinjG <| funext fun i ↦ by
      simpa [map_add, hut i _ t.property, hut i _ s.property, hpair] using congrArg (B (u i)) he
    subst y
    exact Prod.ext rfl (Subtype.ext (add_left_cancel he))
  have hrange : LinearMap.range (f.coprod T.subtype) = P := by
    rw [LinearMap.range_coprod, Submodule.range_subtype, hf, hP]
  refine ⟨(LinearEquiv.ofInjective _ hinj).trans (LinearEquiv.ofEq _ _ hrange), fun z ↦ ?_⟩
  simp only [LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply,
    LinearMap.coprod_apply, Submodule.subtype_apply, f]

/-- **Orthogonal sums of isometric forms are isometric.** If two modules are internal direct sums
of pairwise orthogonal families of submodules indexed by the same type, and the restrictions of the
forms to corresponding members are isometric, then the forms are isometric. -/
theorem equivalent_of_isInternal {M : Type*} [AddCommMonoid M] [Module K M] {ι : Type*}
    [DecidableEq ι] {B : LinearMap.BilinForm K V} {B' : LinearMap.BilinForm K M}
    {N : ι → Submodule K V} {N' : ι → Submodule K M} (hN : DirectSum.IsInternal N)
    (hN' : DirectSum.IsInternal N')
    (hO : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0)
    (hO' : ∀ i j, i ≠ j → ∀ x ∈ N' i, ∀ y ∈ N' j, B' x y = 0)
    (h : ∀ i, (B.restrict (N i)).Equivalent (B'.restrict (N' i))) : B.Equivalent B' := by
  let u i : N i ≃ₗ[K] N' i := (h i).some.toLinearEquiv
  let e := DirectSum.congrLinearEquiv u
  -- Both forms, pulled back to `⨁ i, N i`, agree on pairs of generators.
  have key : B.compl₁₂ (DirectSum.coeLinearMap N) (DirectSum.coeLinearMap N) =
      B'.compl₁₂ (DirectSum.coeLinearMap N' ∘ₗ e.toLinearMap)
        (DirectSum.coeLinearMap N' ∘ₗ e.toLinearMap) := by
    refine DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun x ↦
      DirectSum.linearMap_ext K fun j ↦ LinearMap.ext fun y ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_toLinearMap, e,
      DirectSum.coe_congrLinearEquiv, DirectSum.lmap_lof, DirectSum.coeLinearMap_lof]
    by_cases hij : i = j
    · subst hij
      exact ((h i).some.map_app y x).symm
    · rw [hO i j hij _ x.property _ y.property, hO' i j hij _ (u i x).property _ (u j y).property]
  let c := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  have hc (x : V) : DirectSum.coeLinearMap N (c.symm x) = x := c.apply_symm_apply x
  refine ⟨⟨c.symm ≪≫ₗ e ≪≫ₗ LinearEquiv.ofBijective (DirectSum.coeLinearMap N') hN',
    fun x y ↦ ?_⟩⟩
  -- The isometry decomposes `x`, applies the isometries `u i` and recombines; the first step of
  -- the calculation spells this composite out.
  calc B' (DirectSum.coeLinearMap N' (e (c.symm x))) (DirectSum.coeLinearMap N' (e (c.symm y)))
      = B (DirectSum.coeLinearMap N (c.symm x)) (DirectSum.coeLinearMap N (c.symm y)) :=
        (LinearMap.congr_fun₂ key _ _).symm
    _ = B x y := by rw [hc, hc]

/-- **Orthogonal sums of forms on the summands.** If `V` is the internal direct sum of submodules
`N i`, then any forms `E i` on the `N i` are the restrictions of a form on `V` for which the `N i`
are pairwise orthogonal. This form is symmetric when the `E i` are. -/
theorem exists_forall_restrict_eq_of_isInternal {ι : Type*} [DecidableEq ι]
    {N : ι → Submodule K V} (hN : DirectSum.IsInternal N)
    (E : ∀ i, LinearMap.BilinForm K (N i)) :
    ∃ D : LinearMap.BilinForm K V, (∀ i, D.restrict (N i) = E i) ∧
      (∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, D x y = 0) ∧ ((∀ i, (E i).IsSymm) → D.IsSymm) := by
  -- `D` pairs the components of its arguments in each summand.
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap N) hN
  have he (i : ι) (a : N i) : e (DirectSum.lof K ι (fun i ↦ N i) i a) = a :=
    DirectSum.coeLinearMap_lof N i a
  let p (i : ι) : V →ₗ[K] N i := DirectSum.component K ι (fun i ↦ N i) i ∘ₗ e.symm.toLinearMap
  have hp_same {i : ι} {x : V} (hx : x ∈ N i) : p i x = ⟨x, hx⟩ :=
    hN.ofBijective_coeLinearMap_of_mem hx
  have hp_ne {i k : ι} (hik : k ≠ i) {x : V} (hx : x ∈ N k) : p i x = 0 :=
    hN.ofBijective_coeLinearMap_of_mem_ne hik hx
  let D : LinearMap.BilinForm K V :=
    DirectSum.toModule K ι _ (fun i ↦ (E i).compl₂ (p i)) ∘ₗ e.symm.toLinearMap
  have hD {i : ι} {x : V} (hx : x ∈ N i) (y : V) : D x y = E i ⟨x, hx⟩ (p i y) := by
    have : e.symm x = DirectSum.lof K ι (fun i ↦ N i) i ⟨x, hx⟩ :=
      e.symm_apply_eq.mpr (he i ⟨x, hx⟩).symm
    simp [D, this]
  refine ⟨D, fun i ↦ ?_, fun i k hik x hx y hy ↦ ?_, fun hE ↦ ⟨fun x y ↦ ?_⟩⟩
  · ext x y
    rw [restrict_apply, LinearMap.domRestrict_apply, hD x.property, hp_same y.property]
  · rw [hD hx, hp_ne hik.symm hy, map_zero]
  · -- Both sides are bilinear in the components of `x` and `y`, so it suffices to compare them on
    -- pairs of elements of the summands.
    have key : (D.compl₁₂ e.toLinearMap e.toLinearMap).flip =
        D.compl₁₂ e.toLinearMap e.toLinearMap := by
      refine DirectSum.linearMap_ext K fun i ↦ LinearMap.ext fun a ↦
        DirectSum.linearMap_ext K fun k ↦ LinearMap.ext fun b ↦ ?_
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.compl₁₂_apply,
        LinearEquiv.coe_toLinearMap, he]
      rw [hD b.property, hD a.property]
      rcases eq_or_ne i k with rfl | hik
      · rw [hp_same a.property, hp_same b.property]
        exact (hE i).eq _ _
      · rw [hp_ne hik a.property, hp_ne hik.symm b.property, map_zero, map_zero]
    simpa using LinearMap.congr_fun₂ key (e.symm y) (e.symm x)

/-- The kernel of a restricted form, viewed in the ambient space, consists of the vectors of the
submodule that are left-orthogonal to all of it. -/
theorem mem_map_subtype_ker_restrict_iff {B : LinearMap.BilinForm K V} {W : Submodule K V}
    {x : V} :
    x ∈ (LinearMap.ker (B.restrict W)).map W.subtype ↔ x ∈ W ∧ ∀ y ∈ W, B x y = 0 := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.property, fun z hz ↦ by simpa using congr($hy ⟨z, hz⟩)⟩
  · rintro ⟨hx, h⟩
    refine ⟨⟨x, hx⟩, ?_, rfl⟩
    ext ⟨z, hz⟩
    simpa using h z hz

/-- The radical of the restriction of a reflexive form to `W` is `W ⊓ W^⊥`. -/
theorem map_subtype_ker_restrict_eq_inf_orthogonal {B : LinearMap.BilinForm K V} (hB : B.IsRefl)
    (W : Submodule K V) :
    (LinearMap.ker (B.restrict W)).map W.subtype = W ⊓ B.orthogonal W := by
  ext x
  rw [mem_map_subtype_ker_restrict_iff, Submodule.mem_inf]
  exact and_congr_right fun _ ↦ ⟨fun h y hy ↦ hB _ _ (h y hy), fun h y hy ↦ hB _ _ (h y hy)⟩

/-- **Nullity reduction.** If `C` is right-orthogonal to `A` and the form is left-separating on
`C`, then the kernel of the form restricted to `A ⊔ C` is the kernel of its restriction to `A`. -/
theorem map_subtype_ker_restrict_sup {B : LinearMap.BilinForm K V} {A C : Submodule K V}
    (hAC : ∀ a ∈ A, ∀ c ∈ C, B a c = 0) (hC : (B.restrict C).SeparatingLeft) :
    (LinearMap.ker (B.restrict (A ⊔ C))).map (A ⊔ C).subtype =
      (LinearMap.ker (B.restrict A)).map A.subtype := by
  ext x
  simp only [mem_map_subtype_ker_restrict_iff]
  constructor
  · rintro ⟨hx, h⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hx
    have hc0 : c = 0 := congrArg Subtype.val <| hC ⟨c, hc⟩ fun c' ↦ by
      rw [restrict_apply, LinearMap.domRestrict_apply]
      simpa [hAC a ha c' c'.property] using h c' (Submodule.mem_sup_right c'.property)
    rw [hc0, add_zero] at h ⊢
    exact ⟨ha, fun y hy ↦ h y (Submodule.mem_sup_left hy)⟩
  · rintro ⟨hx, h⟩
    refine ⟨Submodule.mem_sup_left hx, fun y hy ↦ ?_⟩
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
    simp [h a ha, hAC x hx c hc]

/-- **Nullity reduction.** If `C` is right-orthogonal to `A` and the form is left-separating on
`C`, then the form restricted to `A ⊔ C` has the same nullity as its restriction to `A`. -/
theorem finrank_ker_restrict_sup {B : LinearMap.BilinForm K V} {A C : Submodule K V}
    (hAC : ∀ a ∈ A, ∀ c ∈ C, B a c = 0) (hC : (B.restrict C).SeparatingLeft) :
    Module.finrank K (LinearMap.ker (B.restrict (A ⊔ C))) =
      Module.finrank K (LinearMap.ker (B.restrict A)) := by
  rw [← Submodule.finrank_map_subtype_eq, map_subtype_ker_restrict_sup hAC hC,
    Submodule.finrank_map_subtype_eq]

/-- For a reflexive form, a submodule spanning the module together with the kernel has
orthogonal complement equal to the kernel. -/
theorem IsRefl.orthogonal_eq_ker_of_sup_eq_top {B : LinearMap.BilinForm K V}
    (hB : B.IsRefl) {W : Submodule K V} (hW : W ⊔ LinearMap.ker B = ⊤) :
    B.orthogonal W = LinearMap.ker B := by
  rw [orthogonal, ← Submodule.orthogonalBilin_sup_ker B W, hW, ← orthogonal,
    B.orthogonal_top_eq_ker hB]

/-- For a reflexive form, and in particular for an alternating one, the restriction to a
complement of the kernel is nondegenerate. This extends
`LinearMap.IsSymm.nondegenerate_restrict_of_isCompl_ker` from symmetric to reflexive forms, and
holds over an arbitrary commutative semiring. -/
theorem IsRefl.nondegenerate_restrict_of_isCompl_ker {B : LinearMap.BilinForm K V}
    (hB : B.IsRefl) {W : Submodule K V} (hW : IsCompl W (LinearMap.ker B)) :
    (B.restrict W).Nondegenerate :=
  (restrict_nondegenerate_iff_disjoint_orthogonal hB).mpr
    (hB.orthogonal_eq_ker_of_sup_eq_top hW.sup_eq_top ▸ hW.disjoint)

/-- Adjoining a vector whose self-pairing is a right non-zero-divisor from the orthogonal complement
of a left-separating subspace preserves nondegeneracy. -/
theorem restrict_nondegenerate_sup_span_singleton
    (B : LinearMap.BilinForm K V) (hB : B.IsRefl) (W : Submodule K V)
    (hW : (B.restrict W).SeparatingLeft) (x : V) (hxx : B x x ∈ nonZeroDivisorsRight K)
    (hx : x ∈ B.orthogonal W) :
    (B.restrict (W ⊔ Submodule.span K {x})).Nondegenerate := by
  have hcross : ∀ z ∈ Submodule.span K {x}, ∀ w ∈ W, B z w = 0 := by
    intro z hz w hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
    simp [hB.eq_zero (mem_orthogonal_iff.mp hx w hw)]
  -- Nullity reduction leaves only the kernel on the line through x.
  rw [sup_comm, restrict_nondegenerate_iff_disjoint_orthogonal hB, disjoint_iff,
    ← map_subtype_ker_restrict_eq_inf_orthogonal hB, map_subtype_ker_restrict_sup hcross hW]
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  obtain ⟨hz, h⟩ := mem_map_subtype_ker_restrict_iff.mp hz
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
  have ha := h x (Submodule.mem_span_singleton_self x)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at ha
  rw [hxx a ha, zero_smul]
  exact Submodule.zero_mem _

/-- If a submodule and its orthogonal complement span the ambient module of a right-separating
reflexive form, the restriction to the orthogonal complement is nondegenerate. -/
theorem nondegenerate_restrict_orthogonal_of_sup_eq_top {B : LinearMap.BilinForm K V}
    (hB : B.IsRefl) (hsep : B.SeparatingRight) {S : Submodule K V}
    (hS : S ⊔ B.orthogonal S = ⊤) : (B.restrict (B.orthogonal S)).Nondegenerate := by
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hB, disjoint_iff]
  have h := Submodule.orthogonalBilin_sup (B := B) S (B.orthogonal S)
  rw [hS, Submodule.orthogonalBilin_top_eq_ker, separatingRight_iff_flip_ker_eq_bot.mp hsep] at h
  simpa only [orthogonal] using h.symm

/-- If a submodule and its orthogonal complement span the ambient module of a right-separating
reflexive form, the submodule equals its double orthogonal complement. -/
theorem orthogonal_orthogonal_of_sup_eq_top (B : LinearMap.BilinForm K V)
    (hB : B.IsRefl) (hsep : B.SeparatingRight) (S : Submodule K V)
    (hS : S ⊔ B.orthogonal S = ⊤) : B.orthogonal (B.orthogonal S) = S := by
  have hnd := B.nondegenerate_restrict_orthogonal_of_sup_eq_top hB hsep hS
  apply le_antisymm _ (le_orthogonal_orthogonal hB)
  intro x hx
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp (hS ▸ Submodule.mem_top (x := x))
  have ht0 : t = 0 := congrArg Subtype.val <| hnd.2 ⟨t, ht⟩ fun u ↦ by
    have hus := hB.eq_zero (mem_orthogonal_iff.mp u.property s hs)
    rw [restrict_apply, LinearMap.domRestrict_apply]
    simpa [hus] using mem_orthogonal_iff.mp hx u u.property
  simpa [ht0] using hs

/-- The perfect-pairing identification with the dual sends the dual annihilator of a
submodule to its orthogonal complement for a reflexive form. -/
theorem map_dualAnnihilator_toPerfPair_symm (B : LinearMap.BilinForm K V) [B.IsPerfPair]
    (hB : B.IsRefl) (S : Submodule K V) :
    S.dualAnnihilator.map B.toPerfPair.symm.toLinearMap = B.orthogonal S := by
  rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]
  have hmap : B.toPerfPair.toLinearMap = B := LinearMap.ext B.toLinearMap_toPerfPair
  rw [hmap]
  simpa only [LinearMap.flip_flip, orthogonal] using
    (Submodule.comap_dualAnnihilator_eq_orthogonalBilin (LinearMap.flip B) S).trans
      (LinearMap.IsRefl.orthogonalBilin_flip hB S)

/-- The perfect-pairing identification of the flipped form with the dual sends the dual
annihilator of a submodule to its orthogonal complement, for any perfect pairing. -/
theorem map_dualAnnihilator_flip_toPerfPair_symm (B : LinearMap.BilinForm K V) [B.IsPerfPair]
    (S : Submodule K V) :
    S.dualAnnihilator.map ((LinearMap.flip B).toPerfPair.symm : Module.Dual K V →ₗ[K] V) =
      B.orthogonal S := by
  ext m
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm, Submodule.mem_dualAnnihilator,
    mem_orthogonal_iff]
  simp only [toLinearMap_toPerfPair, LinearMap.flip_apply]

/-- Pairing with a submodule vanishes exactly on its orthogonal complement. -/
theorem ker_dualRestrict_comp_flip (B : LinearMap.BilinForm K V) (S : Submodule K V) :
    LinearMap.ker (S.dualRestrict.comp (LinearMap.flip B)) = B.orthogonal S := by
  rw [LinearMap.ker_comp, Submodule.dualRestrict_ker_eq_dualAnnihilator]
  simpa only [orthogonal] using Submodule.comap_dualAnnihilator_eq_orthogonalBilin B S

private theorem flip_restrict_eq_domRestrict (B : LinearMap.BilinForm K V) (S : Submodule K V) :
    LinearMap.flip (B.restrict S) = (S.dualRestrict.comp (LinearMap.flip B)).domRestrict S := by
  ext x y
  simp

end LinearMap.BilinForm

namespace LinearMap.BilinForm

open Module

variable {R : Type u} {M : Type v} [CommRing R] [AddCommGroup M] [Module R M]

/-- The quotient by the orthogonal complement of a submodule is torsion-free. -/
instance isTorsionFree_quotient_orthogonal (B : LinearMap.BilinForm R M) (S : Submodule R M) :
    Module.IsTorsionFree R (M ⧸ B.orthogonal S) := by
  refine Submodule.isTorsionFree_quotient_iff.mpr fun r x hr hx ↦
    mem_orthogonal_iff.mpr fun y hy ↦ ?_
  have h := mem_orthogonal_iff.mp hx y hy
  rw [map_smul, smul_eq_mul] at h
  exact hr.left (h.trans (mul_zero r).symm)

/-- For an anisotropic form, a vector `c` of a submodule `W` that is orthogonal to the kernel of a
linear map `f` on `W` is determined by `f c`: the difference of two such vectors lies in `ker f`
and is orthogonal to itself. -/
theorem eq_of_apply_eq_of_forall_ker_orthogonal {B : LinearMap.BilinForm R M}
    (hB : B.toQuadraticMap.Anisotropic) {W : Submodule R M} {N : Type*} [AddCommGroup N]
    [Module R N] {f : W →ₗ[R] N} {c c' : W} (hcc' : f c = f c')
    (hc : ∀ X, f X = 0 → B (X : M) c = 0) (hc' : ∀ X, f X = 0 → B (X : M) c' = 0) : c = c' := by
  have hd : f (c - c') = 0 := by rw [map_sub, hcc', sub_self]
  have hdd : B (c - c' : W) ((c : M) - c') = 0 := by rw [map_sub, hc _ hd, hc' _ hd, sub_zero]
  rw [← Submodule.coe_sub, ← LinearMap.BilinMap.toQuadraticMap_apply] at hdd
  exact sub_eq_zero.mp (Submodule.coe_eq_zero.mp (hB _ hdd))

/-- For a reflexive form, the polar of the associated quadratic map vanishes between a submodule
`W` and its orthogonal complement. -/
theorem IsRefl.polar_toQuadraticMap_eq_zero_of_mem_orthogonal {B : LinearMap.BilinForm R M}
    (hB : B.IsRefl) {W : Submodule R M} {a c : M} (ha : a ∈ W) (hc : c ∈ B.orthogonal W) :
    QuadraticMap.polar B.toQuadraticMap a c = 0 := by
  have hac : B a c = 0 := hc a ha
  rw [LinearMap.BilinMap.polar_toQuadraticMap, hac, hB _ _ hac, add_zero]

/-- A submodule with perfect flipped restricted pairing is complementary to its right orthogonal
complement. -/
theorem isCompl_orthogonal_of_flip_restrict_bijective
    (B : LinearMap.BilinForm R M) (S : Submodule R M)
    (h : Function.Bijective (LinearMap.flip (B.restrict S))) :
    IsCompl S (B.orthogonal S) := by
  rw [flip_restrict_eq_domRestrict] at h
  let e := LinearEquiv.ofBijective _ h
  rw [← ker_dualRestrict_comp_flip, ← LinearEquiv.ker_comp e.symm]
  apply LinearMap.isCompl_of_proj
  intro y
  apply e.injective
  simp [e]

/-- A submodule with perfect symmetric restricted pairing is complementary to its orthogonal
complement. -/
theorem isCompl_orthogonal_of_restrict_bijective
    (B : LinearMap.BilinForm R M) (S : Submodule R M) (hB : (B.restrict S).IsSymm)
    (h : Function.Bijective (B.restrict S)) :
    IsCompl S (B.orthogonal S) := by
  have hflip : LinearMap.flip (B.restrict S) = B.restrict S := by
    ext x y
    rw [LinearMap.flip_apply]
    exact hB.eq y x
  exact B.isCompl_orthogonal_of_flip_restrict_bijective S (hflip ▸ h)

/-- A perfect pairing restricts to a perfect pairing on any submodule complementary to its
orthogonal complement. No symmetry, reflexivity, field, or finite generation hypothesis is
needed. -/
theorem isPerfPair_restrict_of_isCompl_orthogonal
    (B : LinearMap.BilinForm R M) [B.IsPerfPair]
    (S : Submodule R M) (hS : IsCompl S (B.orthogonal S)) :
    (B.restrict S).IsPerfPair := by
  -- The summand is reflexive as a module, so bijectivity on the right suffices.
  have : Module.IsReflexive R M := Module.IsReflexive.of_isPerfPair B
  have : Module.IsReflexive R S := Module.IsReflexive.of_split S.subtype
    (S.projectionOnto _ hS) (Submodule.projectionOnto_comp_subtype hS)
  refine LinearMap.IsPerfPair.flip <|
    LinearMap.IsPerfPair.of_bijective (LinearMap.flip (B.restrict S)) ⟨?_, ?_⟩
  · exact (restrict_separatingRight_iff_disjoint_orthogonal.mpr hS.disjoint).flip_injective
  · have hF : Function.Surjective (S.dualRestrict.comp (LinearMap.flip B)) :=
      (Submodule.dualRestrict_surjective_of_isComplemented (S := S) ⟨_, hS⟩).comp
        (LinearMap.IsPerfPair.bijective_right B).surjective
    rw [flip_restrict_eq_domRestrict, LinearMap.surjective_domRestrict_iff hF,
      ker_dualRestrict_comp_flip]
    exact hS.codisjoint

/-- A perfect pairing restricts to a perfect pairing on the orthogonal complement of any
submodule complementary to its orthogonal complement. No reflexivity is needed. -/
theorem isPerfPair_restrict_orthogonal (B : LinearMap.BilinForm R M) [B.IsPerfPair]
    {S : Submodule R M} (hS : IsCompl S (B.orthogonal S)) :
    (B.restrict (B.orthogonal S)).IsPerfPair := by
  have := B.isPerfPair_restrict_of_isCompl_orthogonal S hS
  -- `T = B.orthogonal S` is complementary to its left orthogonal, which contains `S`: if `t` lies
  -- in both, then `t - s` pairs to zero with `S ⊔ T = ⊤` for the `s ∈ S` with `B s = B t` on `S`.
  refine LinearMap.IsPerfPair.flip <| isPerfPair_restrict_of_isCompl_orthogonal (LinearMap.flip B)
    _ ⟨Submodule.disjoint_def.mpr fun t ht hL ↦ ?_, hS.codisjoint.symm.mono_right
      fun s hs ↦ mem_orthogonal_iff.mpr fun u hu ↦ mem_orthogonal_iff.mp hu s hs⟩
  obtain ⟨s, hs⟩ := (LinearMap.IsPerfPair.bijective_left (B.restrict S)).surjective
    ((B t).domRestrict S)
  have hts : B (t - s) = B 0 := by
    ext m
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      (hS.sup_eq_top ▸ Submodule.mem_top : m ∈ S ⊔ B.orthogonal S)
    have hsa : B s a = B t a := LinearMap.congr_fun hs ⟨a, ha⟩
    have htb : B t b = 0 := mem_orthogonal_iff.mp hL b hb
    have hsb : B s b = 0 := mem_orthogonal_iff.mp hb s s.property
    simp [hsa, htb, hsb]
  have hst := sub_eq_zero.mp ((LinearMap.IsPerfPair.bijective_left B).injective hts)
  exact Submodule.disjoint_def.mp hS.disjoint t (hst ▸ s.property) ht

/-- Adjoining an orthogonal summand to an internal orthogonal decomposition of its complement
gives an internal orthogonal decomposition of the ambient module. -/
theorem IsRefl.isInternal_orthogonal_finCons {B : LinearMap.BilinForm R M} (hB : B.IsRefl)
    (S : Submodule R M) (hc : IsCompl S (B.orthogonal S)) {k : ℕ}
    (N : Fin k → Submodule R (B.orthogonal S)) (hN : DirectSum.IsInternal N)
    (horth : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) :
    let P := Fin.cons S (fun i ↦ (N i).map (B.orthogonal S).subtype)
    DirectSum.IsInternal P ∧
      ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j, B x y = 0 := by
  classical
  let T := B.orthogonal S
  let Q := fun i ↦ (N i).map T.subtype
  let P : Fin (k + 1) → Submodule R M := Fin.cons S Q
  have hQle : ∀ i, Q i ≤ T := by
    rintro i _ ⟨x, _, rfl⟩
    exact x.property
  have hT : iSup Q = T := by
    rw [← Submodule.map_iSup, hN.submodule_iSup_eq_top,
      Submodule.map_top, Submodule.range_subtype]
  have hQ := T.subtype.iSupIndep_map T.injective_subtype hN.submodule_iSupIndep
  have hind : iSupIndep P := by
    intro i
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · apply hc.disjoint.mono_right
      refine iSup_le (Fin.cases (by simp [P]) (fun j ↦ ?_))
      exact iSup_le fun _ ↦ hQle j
    · have hother : (⨆ j ≠ i.succ, P j) = S ⊔ ⨆ j ≠ i, Q j := by
        apply eq_of_forall_ge_iff
        intro U
        simp [iSup_le_iff, Fin.forall_fin_succ, P, (Fin.succ_ne_zero i).symm]
      rw [hother]
      apply Disjoint.symm
      exact (hQ i).symm.disjoint_sup_left_of_disjoint_sup_right
        (hc.disjoint.mono_right (sup_le (iSup_le fun j ↦ iSup_le fun _ ↦ hQle j) (hQle i)))
  refine ⟨(DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
    ⟨hind, ?_⟩, ?_⟩
  · apply eq_top_iff.mpr
    rw [← hc.sup_eq_top]
    exact sup_le (le_iSup P 0) (hT.symm.trans_le (iSup_le fun i ↦ le_iSup P i.succ))
  · intro i j
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    all_goals intro hij
    · exact (hij rfl).elim
    · rintro x hx _ ⟨y, _, rfl⟩
      exact y.property x hx
    · rintro _ ⟨x, _, rfl⟩ y hy
      exact hB.eq_zero (x.property y hy)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      exact horth i j (fun h ↦ hij (congrArg Fin.succ h)) x hx y hy

/-- A vector `x` whose self-pairing `B x x` is a non-zero-divisor dividing every pairing `B x y`
spans an orthogonal direct summand. Over a field this is the condition `B x x ≠ 0`; over a
valuation ring it says that `B x x` has minimal valuation among the pairings of `x`. -/
theorem isCompl_span_singleton_orthogonal_of_dvd (B : LinearMap.BilinForm R M) {x : M}
    (hx : B x x ∈ nonZeroDivisors R) (hdvd : ∀ y, B x x ∣ B x y) :
    IsCompl (R ∙ x) (B.orthogonal (R ∙ x)) := by
  refine ⟨Submodule.disjoint_def.mpr fun y hy hy' ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    have hc := (mem_orthogonal_iff.mp hy') x (Submodule.mem_span_singleton_self x)
    rw [map_smul, smul_eq_mul] at hc
    rw [(mem_nonZeroDivisors_iff_right.mp hx) c hc, zero_smul]
  · refine eq_top_iff.mpr fun z _ ↦ ?_
    obtain ⟨k, hk⟩ := hdvd z
    refine Submodule.mem_sup.mpr ⟨k • x, Submodule.smul_mem _ k
      (Submodule.mem_span_singleton_self x), z - k • x, mem_orthogonal_iff.mpr fun n hn ↦ ?_,
      add_sub_cancel _ _⟩
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hn
    simp only [map_smul, map_sub, LinearMap.smul_apply, smul_eq_mul, hk]
    ring

/-- Adjoining a vector `x` to an orthogonal basis of the orthogonal complement of `x` gives an
orthogonal basis of the whole module, for a reflexive form, provided the self-pairing `B x x` is a
non-zero-divisor dividing every pairing `B x y`. Over a field this says `B x x ≠ 0`.
The resulting basis starts with `x`, followed by the supplied basis of its complement. -/
theorem IsRefl.exists_orthogonal_basis_of_orthogonal_span_singleton {B : LinearMap.BilinForm R M}
    (hB : B.IsRefl) {x : M} (hx : B x x ∈ nonZeroDivisors R) (hdvd : ∀ y, B x x ∣ B x y)
    {d : ℕ} {v : Basis (Fin d) R (B.orthogonal (R ∙ x))}
    (hv : (B.restrict (B.orthogonal (R ∙ x))).iIsOrtho v) :
    ∃ b : Basis (Fin (d + 1)) R M, B.iIsOrtho b ∧
      b 0 = x ∧ ∀ i, b i.succ = (v i : M) := by
  have hc := B.isCompl_span_singleton_orthogonal_of_dvd hx hdvd
  have hli : ∀ c : R, ∀ y ∈ B.orthogonal (R ∙ x), c • x + y = 0 → c = 0 := fun c y hy hcy ↦ by
    have hcx : c • x ∈ B.orthogonal (R ∙ x) := by
      rw [eq_neg_of_add_eq_zero_left hcy]
      exact neg_mem hy
    have hzero : c • x = 0 :=
      Submodule.disjoint_def.mp hc.disjoint (c • x) (Submodule.smul_mem _ c
        (Submodule.mem_span_singleton_self x)) hcx
    have h := congrArg (B x) hzero
    rw [map_smul, smul_eq_mul, map_zero] at h
    exact mem_nonZeroDivisors_iff_right.mp hx c h
  have hsp : ∀ z : M, ∃ c : R, z + c • x ∈ B.orthogonal (R ∙ x) := fun z ↦ by
    obtain ⟨w, hw, y, hy, hwy⟩ := Submodule.mem_sup.mp
      (hc.sup_eq_top ▸ (Submodule.mem_top : z ∈ (⊤ : Submodule R M)))
    obtain ⟨k, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨-k, by simpa [← hwy, add_comm, add_left_comm, add_assoc] using hy⟩
  refine ⟨Basis.mkFinCons x v hli hsp, ?_, ?_, ?_⟩
  rotate_left
  · simp [Basis.coe_mkFinCons]
  · intro i
    simp [Basis.coe_mkFinCons]
  rw [iIsOrtho_def, Basis.coe_mkFinCons]
  intro i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;> intro hij <;>
    simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
  · exact (hij rfl).elim
  · simpa [orthogonal] using (v j).property
  · exact hB.eq_zero (by simpa [orthogonal] using (v i).property)
  · simpa using iIsOrtho_def.1 hv i j fun h => hij (congrArg Fin.succ h)

/-- A vector with unit self-pairing spans an orthogonal direct summand. -/
theorem isCompl_span_singleton_orthogonal_of_isUnit
    (B : LinearMap.BilinForm R M) (x : M) (hx : IsUnit (B x x)) :
    IsCompl (R ∙ x) (B.orthogonal (R ∙ x)) :=
  B.isCompl_span_singleton_orthogonal_of_dvd hx.mem_nonZeroDivisors fun _ ↦ hx.dvd

/-- Adjoining a vector `x` with unit self-pairing to an orthogonal basis `t` of its orthogonal
complement with unit self-pairings gives an orthogonal basis of the whole module with unit
self-pairings, for a reflexive form. Its diagonal is `B x x` followed by the diagonal of `t`. -/
theorem IsRefl.exists_orthogonal_basis_isUnit_apply_self_eq_cons {B : LinearMap.BilinForm R M}
    (hB : B.IsRefl) {x : M} (hx : IsUnit (B x x)) {d : ℕ}
    {t : Basis (Fin d) R (B.orthogonal (R ∙ x))}
    (ht : (B.restrict (B.orthogonal (R ∙ x))).iIsOrtho t) (htu : ∀ i, IsUnit (B (t i) (t i))) :
    ∃ c : Basis (Fin (d + 1)) R M, B.iIsOrtho c ∧ (∀ i, IsUnit (B (c i) (c i))) ∧
      ∀ i, B (c i) (c i) = (Fin.cons (B x x) fun j ↦ B (t j) (t j) : Fin (d + 1) → R) i := by
  obtain ⟨c, hc, hc0, hcs⟩ := hB.exists_orthogonal_basis_of_orthogonal_span_singleton
    hx.mem_nonZeroDivisors (fun _ ↦ hx.dvd) ht
  have hcd (i : Fin (d + 1)) :
      B (c i) (c i) = (Fin.cons (B x x) fun j ↦ B (t j) (t j) : Fin (d + 1) → R) i :=
    Fin.cases (by rw [hc0, Fin.cons_zero]) (fun j ↦ by rw [hcs, Fin.cons_succ]) i
  refine ⟨c, hc, fun i ↦ ?_, hcd⟩
  rw [hcd]
  exact Fin.cases hx htu i

section HyperbolicPair

open Submodule

variable {B : LinearMap.BilinForm R M}

/-- Two vectors whose value under an alternating form is a non-zero-divisor are linearly
independent. -/
theorem IsAlt.linearIndependent_pair_of_mem_nonZeroDivisors (hB : B.IsAlt) {e f : M}
    (hd : B e f ∈ nonZeroDivisors R) : LinearIndependent R ![e, f] :=
  -- The Gram matrix of `![e, f]` is `B e f • !![0, 1; -1, 0]`, of determinant `1`.
  linearIndependent_of_isUnit_det (B := B) hd (G := !![0, 1; -1, 0])
    (fun i j => by fin_cases i <;> fin_cases j <;> simp [hB.self_eq_zero, ← hB.neg_eq e f])
    (by simp)

/-- **A pair whose value divides its pairings splits off orthogonally.** If `B e f` is a
non-zero-divisor dividing every `B e u` and every `B f u`, then the span of `e` and `f` and its
orthogonal complement are complementary. The component of `u` in the orthogonal complement is
`u + b • e - a • f`, where `B e u = B e f * a` and `B f u = B e f * b`. When `B e f = -1` (that
is, `B f e = 1`) this is `LinearMap.BilinForm.IsAlt.isCompl_span_pair_orthogonal`. -/
theorem IsAlt.isCompl_span_pair_orthogonal_of_dvd (hB : B.IsAlt) {e f : M}
    (hd : B e f ∈ nonZeroDivisors R) (hdvd : ∀ u, B e f ∣ B e u ∧ B e f ∣ B f u) :
    IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) := by
  have hfe : B f e = -B e f := (hB.neg_eq e f).symm
  refine ⟨disjoint_iff_inf_le.2 fun v ⟨hv, hv'⟩ => ?_,
    codisjoint_iff.2 (eq_top_iff.2 fun u _ => ?_)⟩
  · obtain ⟨a, b, rfl⟩ := mem_span_pair.1 hv
    obtain ⟨he, hf⟩ : B e (a • e + b • f) = 0 ∧ B f (a • e + b • f) = 0 := by
      simpa [orthogonal] using hv'
    simp only [map_add, map_smul, smul_eq_mul, hB.self_eq_zero, hfe, mul_zero, zero_add,
      add_zero, mul_neg, neg_eq_zero] at he hf
    rw [mem_nonZeroDivisors_iff_right.1 hd a hf, mem_nonZeroDivisors_iff_right.1 hd b he,
      zero_smul, zero_smul, add_zero]
    exact zero_mem _
  · obtain ⟨a, ha⟩ := (hdvd u).1
    obtain ⟨b, hb⟩ := (hdvd u).2
    refine mem_sup.2 ⟨a • f - b • e, sub_mem (smul_mem _ _ (subset_span (by simp)))
      (smul_mem _ _ (subset_span (by simp))), u + b • e - a • f, ?_, by abel⟩
    refine mem_orthogonal_iff.2 fun n hn => ?_
    obtain ⟨s, t, rfl⟩ := mem_span_pair.1 hn
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, hB.self_eq_zero, hfe, ha, hb]
    ring

/-- If two vectors pair to a unit under an alternating form, their span and its orthogonal
complement are complementary. -/
theorem IsAlt.isCompl_span_pair_orthogonal_of_isUnit (hB : B.IsAlt) {e f : M}
    (hef : IsUnit (B e f)) : IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) :=
  hB.isCompl_span_pair_orthogonal_of_dvd hef.mem_nonZeroDivisors fun _ ↦ ⟨hef.dvd, hef.dvd⟩

variable (hB : B.IsAlt) {e f : M} (hfe : B f e = 1)
include hB hfe

/-- If `B f e = 1` for an alternating form, then `B e f = -1`. -/
theorem IsAlt.apply_eq_neg_one_of_apply_eq_one : B e f = -1 := by rw [← hB.neg_eq, hfe]

/-- Reversing a normalized pair of an alternating form gives a unit pairing. -/
theorem IsAlt.isUnit_apply_of_apply_eq_one : IsUnit (B e f) := by
  rw [hB.apply_eq_neg_one_of_apply_eq_one hfe]
  exact isUnit_neg_one

/-- Pairing `e` of a hyperbolic pair `e, f` with `a • e + b • f` gives `-b`. -/
theorem IsAlt.apply_smul_add_smul_fst (a b : R) : B e (a • e + b • f) = -b := by
  simp [hB.apply_eq_neg_one_of_apply_eq_one hfe, hB.self_eq_zero]

/-- Pairing `f` of a hyperbolic pair `e, f` with `a • e + b • f` gives `a`. -/
theorem IsAlt.apply_smul_add_smul_snd (a b : R) : B f (a • e + b • f) = a := by
  simp [hfe, hB.self_eq_zero]

/-- Two vectors pairing to `1` under an alternating form are linearly independent. -/
theorem IsAlt.linearIndependent_pair_of_apply_eq_one : LinearIndependent R ![e, f] :=
  hB.linearIndependent_pair_of_mem_nonZeroDivisors
    (hB.isUnit_apply_of_apply_eq_one hfe).mem_nonZeroDivisors

/-- The projection `u ↦ u - B f u • e + B e u • f` lands in the orthogonal complement of the span
of the hyperbolic pair `e, f`. -/
theorem IsAlt.sub_smul_add_smul_mem_orthogonal_span_pair (u : M) :
    u - B f u • e + B e u • f ∈ B.orthogonal (span R {e, f}) := by
  simp [orthogonal, hfe, hB.apply_eq_neg_one_of_apply_eq_one hfe, hB.self_eq_zero]

/-- The span of a hyperbolic pair `e, f` and its orthogonal complement are complementary: the
span carries a nondegenerate form, so no nondegeneracy of the ambient form is needed. -/
theorem IsAlt.isCompl_span_pair_orthogonal :
    IsCompl (span R {e, f}) (B.orthogonal (span R {e, f})) :=
  hB.isCompl_span_pair_orthogonal_of_isUnit (hB.isUnit_apply_of_apply_eq_one hfe)

end HyperbolicPair

end LinearMap.BilinForm

namespace LinearMap.BilinForm

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] {B : LinearMap.BilinForm K V}

/-- For a nondegenerate form in finite dimension, the orthogonal complement
of an intersection is the sum of the orthogonal complements. -/
theorem orthogonal_inf (B : LinearMap.BilinForm K V) (hB : B.Nondegenerate)
    (S T : Submodule K V) :
    B.orthogonal (S ⊓ T) = B.orthogonal S ⊔ B.orthogonal T := by
  refine ((Submodule.eq_of_le_of_finrank_le
    (sup_le (orthogonal_le inf_le_left) (orthogonal_le inf_le_right)) ?_).symm)
  have hsup : B.orthogonal S ⊓ B.orthogonal T = B.orthogonal (S ⊔ T) :=
    (Submodule.orthogonalBilin_sup (B := B) S T).symm
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (B.orthogonal S) (B.orthogonal T)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq S T
  rw [hsup] at h1
  simp only [finrank_orthogonal hB] at h1 ⊢
  have := Submodule.finrank_le S
  have := Submodule.finrank_le T
  have := Submodule.finrank_le (S ⊔ T)
  have := Submodule.finrank_le (S ⊓ T)
  omega

/-- For a nondegenerate reflexive form in finite dimension, the restriction to the orthogonal
complement of a subspace is nondegenerate exactly when the restriction to the subspace is: both
say that the subspace meets its orthogonal complement only in zero. -/
theorem restrict_orthogonal_nondegenerate_iff (hB : B.Nondegenerate) (hB' : B.IsRefl)
    {W : Submodule K V} :
    (B.restrict (B.orthogonal W)).Nondegenerate ↔ (B.restrict W).Nondegenerate := by
  rw [restrict_nondegenerate_iff_disjoint_orthogonal hB',
    restrict_nondegenerate_iff_disjoint_orthogonal hB', orthogonal_orthogonal hB hB',
    disjoint_comm]

/-- For a reflexive form with anisotropic diagonal in finite dimension, an inner product for
instance, every subspace is complemented by its orthogonal complement. -/
theorem isCompl_orthogonal_of_anisotropic (hB : B.IsRefl) (hani : B.toQuadraticMap.Anisotropic)
    (W : Submodule K V) : IsCompl W (B.orthogonal W) :=
  (isCompl_orthogonal_iff_disjoint hB).mpr <|
    Submodule.disjoint_def.mpr fun x hx hx' ↦ hani x (by simpa using hx' x hx)

/-- The orthogonal complement of a vector with nonzero self-pairing has codimension one,
without any symmetry or characteristic assumption on the bilinear form. -/
theorem finrank_orthogonal_span_singleton_add_one (B : LinearMap.BilinForm K V) {x : V}
    (hx : B x x ≠ 0) : finrank K (B.orthogonal (K ∙ x)) + 1 = finrank K V := by
  simpa only [finrank_span_singleton (ne_zero_of_not_isOrtho_self x hx), add_comm] using
    Submodule.finrank_add_eq_of_isCompl (B.isCompl_span_singleton_orthogonal hx)

omit [FiniteDimensional K V] in
/-- The orthogonal complement of a subspace has at least the complementary dimension:
`dim V ≤ dim W + dim Wᗮ`. No reflexivity or nondegeneracy is needed. When `V` is
finite-dimensional, the defect is the dimension of `W ∩ ker B`
(`LinearMap.BilinForm.finrank_add_finrank_orthogonal'`); in infinite dimension `finrank K V` is
`0`, so the inequality holds by the junk value. -/
theorem finrank_le_finrank_add_finrank_orthogonal (B : LinearMap.BilinForm K V)
    (W : Submodule K V) : finrank K V ≤ finrank K W + finrank K (B.orthogonal W) := by
  by_cases hV : FiniteDimensional K V
  · rw [finrank_add_finrank_orthogonal']
    exact Nat.le_add_right _ _
  · rw [Module.finrank_of_not_finite hV]
    exact Nat.zero_le _

omit [FiniteDimensional K V] in
/-- A subspace containing its orthogonal complement has at least half the dimension of the
ambient space. No reflexivity or nondegeneracy is needed. In infinite dimension `finrank K V` is
`0`, so the inequality holds by the junk value. -/
theorem finrank_le_two_mul_finrank_of_orthogonal_le {W : Submodule K V}
    (h : B.orthogonal W ≤ W) : finrank K V ≤ 2 * finrank K W := by
  by_cases hV : FiniteDimensional K V
  · have hle := B.finrank_le_finrank_add_finrank_orthogonal W
    have hmono := Submodule.finrank_mono h
    omega
  · rw [Module.finrank_of_not_finite hV]
    exact Nat.zero_le _

/-- A totally isotropic subspace of a nondegenerate bilinear space, one contained in its
orthogonal complement, has at most half the dimension of the ambient space. -/
theorem two_mul_finrank_le_finrank_of_le_orthogonal (hB : B.Nondegenerate) {W : Submodule K V}
    (h : W ≤ B.orthogonal W) : 2 * finrank K W ≤ finrank K V := by
  have horth := B.finrank_orthogonal hB W
  have hmono := Submodule.finrank_mono h
  have hle := Submodule.finrank_le W
  omega

/-- The orthogonal complement of the span of two vectors pairing nontrivially under an alternating
form has codimension two. -/
theorem IsAlt.finrank_orthogonal_span_pair_add_two (hB : B.IsAlt) {e f : V} (hef : B e f ≠ 0) :
    finrank K (B.orthogonal (Submodule.span K {e, f})) + 2 = finrank K V := by
  have h := Submodule.finrank_add_eq_of_isCompl
    (hB.isCompl_span_pair_orthogonal_of_isUnit hef.isUnit)
  have hU : finrank K (Submodule.span K {e, f}) = 2 := by
    rw [← Matrix.range_cons_cons_empty e f ![], finrank_span_eq_card
      (hB.linearIndependent_pair_of_mem_nonZeroDivisors hef.isUnit.mem_nonZeroDivisors),
      Fintype.card_fin]
  omega

variable [Invertible (2 : K)]

omit [FiniteDimensional K V] in
/-- A vector with nonzero self-pairing extends to an orthogonal basis of a symmetric bilinear
space, with that vector in the first position. -/
theorem IsSymm.exists_orthogonal_basis_apply_zero_eq (hB : B.IsSymm) {x : V}
    (hx : B x x ≠ 0) {n : ℕ} (hdim : finrank K V = n + 1) :
    ∃ b : Basis (Fin (n + 1)) K V, B.IsOrthoᵢ b ∧ b 0 = x := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  have hN : finrank K (B.orthogonal (K ∙ x)) = n := by
    have h := B.finrank_orthogonal_span_singleton_add_one hx
    omega
  obtain ⟨v, hv⟩ := exists_orthogonal_basis (isSymm_iff.mp (hB.restrict (B.orthogonal (K ∙ x))))
  let v' := v.reindex (finCongr hN)
  have hv' : (B.restrict (B.orthogonal (K ∙ x))).IsOrthoᵢ v' := by
    intro i j hij
    simpa only [Function.onFun, v', Basis.reindex_apply] using
      hv ((finCongr hN).symm.injective.ne hij)
  obtain ⟨b, hb, hzero, -⟩ := hB.isRefl.exists_orthogonal_basis_of_orthogonal_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hx) (fun _ ↦ hx.isUnit.dvd) hv'
  exact ⟨b, hb, hzero⟩

omit [FiniteDimensional K V] in
/-- An orthogonal pair with nonzero self-pairings extends to an orthogonal basis of a symmetric
bilinear space, with the pair in the first two positions. -/
theorem IsSymm.exists_orthogonal_basis_apply_zero_one_eq (hB : B.IsSymm) {x y : V}
    (hx : B x x ≠ 0) (hy : B y y ≠ 0) (hxy : B x y = 0) {n : ℕ}
    (hdim : finrank K V = n + 2) :
    ∃ b : Basis (Fin (n + 2)) K V, B.IsOrthoᵢ b ∧ b 0 = x ∧ b 1 = y := by
  have : FiniteDimensional K V := Module.finite_of_finrank_pos (by omega)
  let N := B.orthogonal (K ∙ x)
  let y' : N := ⟨y, by simpa [N, orthogonal] using hxy⟩
  have hN : finrank K N = n + 1 := by
    have h := B.finrank_orthogonal_span_singleton_add_one hx
    dsimp only [N]
    omega
  obtain ⟨v, hv, hvzero⟩ := (hB.restrict N).exists_orthogonal_basis_apply_zero_eq
    (x := y') hy hN
  obtain ⟨b, hb, hbzero, hbsucc⟩ := hB.isRefl.exists_orthogonal_basis_of_orthogonal_span_singleton
    (mem_nonZeroDivisors_of_ne_zero hx) (fun _ ↦ hx.isUnit.dvd) hv
  exact ⟨b, hb, hbzero, (hbsucc 0).trans (congrArg Subtype.val hvzero)⟩

end LinearMap.BilinForm

namespace LinearMap

/-- Composing a reflexive bilinear map with an injective map of its values keeps it reflexive. -/
theorem IsRefl.compr₂_of_injective {R M Q Q' : Type*} [CommSemiring R]
    [AddCommMonoid M] [Module R M] [AddCommMonoid Q] [Module R Q] [AddCommMonoid Q'] [Module R Q']
    {B : M →ₗ[R] M →ₗ[R] Q} (hB : B.IsRefl) {e : Q →ₗ[R] Q'} (he : Function.Injective e) :
    (B.compr₂ e).IsRefl := fun x y h ↦ by
  rw [compr₂_apply, ← map_zero e, he.eq_iff] at h
  rw [compr₂_apply, hB x y h, map_zero]

/-- Vectors of `W` and of `W^⊥` do not pair, so a reflexive form splits on `W + W^⊥`. -/
theorem IsRefl.apply_add_add_of_mem {R M Q : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid Q] [Module R Q] {B : M →ₗ[R] M →ₗ[R] Q} (hB : B.IsRefl)
    {W : Submodule R M} {w₁ w₂ u₁ u₂ : M} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ W)
    (hu₁ : u₁ ∈ W.orthogonalBilin B) (hu₂ : u₂ ∈ W.orthogonalBilin B) :
    B (w₁ + u₁) (w₂ + u₂) = B w₁ w₂ + B u₁ u₂ := by
  simp [hu₂ w₁ hw₁, hB _ _ (hu₁ w₂ hw₂)]

/-- **Identifying a line with the scalars turns an injective line-valued form into a
nondegenerate bilinear form.** If `L : V → Hom(V, Q)` is injective and `Q` is one-dimensional,
then some linear equivalence `e : Q ≃ K` makes `e ∘ L` a nondegenerate bilinear form on `V`. -/
theorem exists_nondegenerate_compr₂_of_injective {K V Q : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup Q] [Module K Q]
    {L : V →ₗ[K] V →ₗ[K] Q} (hinj : Function.Injective L) (hQ : Module.finrank K Q = 1) :
    ∃ e : Q ≃ₗ[K] K, BilinForm.Nondegenerate (L.compr₂ e.toLinearMap) := by
  have : FiniteDimensional K Q := Module.finite_of_finrank_eq_succ hQ
  refine ⟨LinearEquiv.ofFinrankEq Q K (by rw [hQ, Module.finrank_self]),
    .ofSeparatingLeft fun v hv ↦ hinj ?_⟩
  rw [map_zero]
  ext w
  simpa using hv w

/-- **Isotropic subspaces of a line-valued nondegenerate form have at most half the dimension.**
If `L : V → Hom(V, Q)` is injective, `Q` is one-dimensional and `L` vanishes on `W × W`, then
`2 dim W ≤ dim V`. Identifying `Q` with the scalars turns `L` into a nondegenerate bilinear form
for which `W` is contained in its orthogonal. This is the dimension bound for subspaces isotropic
for the Levi form of a contact structure. -/
theorem two_mul_finrank_le_finrank_of_apply_eq_zero_of_injective {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup Q] [Module K Q]
    {L : V →ₗ[K] V →ₗ[K] Q}
    (hinj : Function.Injective L) (hQ : Module.finrank K Q = 1) {W : Submodule K V}
    (hW : ∀ v ∈ W, ∀ w ∈ W, L v w = 0) : 2 * Module.finrank K W ≤ Module.finrank K V := by
  obtain ⟨e, hB⟩ := exists_nondegenerate_compr₂_of_injective hinj hQ
  exact BilinForm.two_mul_finrank_le_finrank_of_le_orthogonal hB fun w hw ↦
    BilinForm.mem_orthogonal_iff.2 fun v hv ↦ by simp [hW v hv w hw]

/-- **Isotropic subspaces of half the dimension are maximal.** If `L : V → Hom(V, Q)` is
injective, `Q` is one-dimensional, `L` vanishes on `W × W` and `2 dim W = dim V`, then every
vector `a` with `L a b = 0` for all `b ∈ W` lies in `W`. This is the maximality of Lagrangian
subspaces for a line-valued nondegenerate form, such as the Levi form of a contact structure. -/
theorem mem_of_apply_eq_zero_of_two_mul_finrank_eq {K V Q : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] [AddCommGroup Q] [Module K Q]
    {L : V →ₗ[K] V →ₗ[K] Q} (hinj : Function.Injective L) (hQ : Module.finrank K Q = 1)
    {W : Submodule K V} (hW : ∀ v ∈ W, ∀ w ∈ W, L v w = 0)
    (hdim : 2 * Module.finrank K W = Module.finrank K V) {a : V} (ha : ∀ b ∈ W, L a b = 0) :
    a ∈ W := by
  obtain ⟨e, hB⟩ := exists_nondegenerate_compr₂_of_injective hinj hQ
  -- The flipped form `B b a = e (L a b)` is nondegenerate, and `W` is its own orthogonal.
  let B : LinearMap.BilinForm K V := BilinForm.flip (L.compr₂ e.toLinearMap)
  have hle : W ≤ B.orthogonal W := fun v hv ↦ (BilinForm.mem_orthogonal_iff).2 fun w hw ↦ by
    simp [B, hW v hv w hw]
  have heq : W = B.orthogonal W :=
    Submodule.eq_of_le_of_finrank_eq hle (by rw [BilinForm.finrank_orthogonal hB.flip]; omega)
  rw [heq, BilinForm.mem_orthogonal_iff]
  intro b hb
  simp [B, ha b hb]

/-- **Double orthogonality for a line-valued form.** If `L : V → Hom(V, Q)` is injective and
reflexive, and `Q` is one-dimensional, then the orthogonal of the orthogonal of any subspace `W` is
`W`. Identifying `Q` with the scalars turns `L` into a nondegenerate reflexive bilinear form. -/
theorem IsRefl.orthogonalBilin_orthogonalBilin_of_injective {K V Q : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [AddCommGroup Q] [Module K Q]
    {L : V →ₗ[K] V →ₗ[K] Q} (hL : L.IsRefl) (hinj : Function.Injective L)
    (hQ : Module.finrank K Q = 1) (W : Submodule K V) :
    (W.orthogonalBilin L).orthogonalBilin L = W := by
  obtain ⟨e, hnd⟩ := exists_nondegenerate_compr₂_of_injective hinj hQ
  have h := BilinForm.orthogonal_orthogonal hnd (hL.compr₂_of_injective e.injective) W
  rwa [BilinForm.orthogonal, BilinForm.orthogonal,
    Submodule.orthogonalBilin_compr₂_of_injective e.injective,
    Submodule.orthogonalBilin_compr₂_of_injective e.injective] at h

end LinearMap

namespace LinearMap.BilinForm

variable {K V : Type*} [CommRing K] [IsDomain K] [NeZero (2 : K)]
  [AddCommGroup V] [Module K V]

/-- Given three mutually orthogonal vectors with nonzero self-pairings, every vector is
orthogonal to a vector with nonzero self-pairing which is also orthogonal to one of the three.
This supplies the shared vector in comparisons of orthogonal bases in dimension at least three. -/
theorem exists_apply_self_ne_zero_isOrtho_pair (B : LinearMap.BilinForm K V)
    (v : Fin 3 → V) (hv : B.IsOrthoᵢ v) (hvv : ∀ i, B (v i) (v i) ≠ 0) (u : V) :
    ∃ z : V, B z z ≠ 0 ∧ B u z = 0 ∧ ∃ k : Fin 3, B (v k) z = 0 := by
  let a : Fin 3 → K := fun i ↦ B (v i) (v i)
  let c : Fin 3 → K := fun i ↦ B u (v i)
  have pair (i j k : Fin 3) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
      (h : a i * c j ^ 2 + a j * c i ^ 2 ≠ 0) :
      ∃ z : V, B z z ≠ 0 ∧ B u z = 0 ∧ ∃ k : Fin 3, B (v k) z = 0 := by
    refine ⟨c j • v i - c i • v j, ?_, ?_, k, ?_⟩
    · have heq : B (c j • v i - c i • v j) (c j • v i - c i • v j) =
          a i * c j ^ 2 + a j * c i ^ 2 := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
          hv hij, hv hij.symm, a]
        ring
      exact heq ▸ h
    · simp only [map_sub, map_smul, smul_eq_mul, c]
      ring
    · simp [hv hki, hv hkj]
  by_cases h01 : a 0 * c 1 ^ 2 + a 1 * c 0 ^ 2 ≠ 0
  · exact pair 0 1 2 (by decide) (by decide) (by decide) h01
  by_cases h02 : a 0 * c 2 ^ 2 + a 2 * c 0 ^ 2 ≠ 0
  · exact pair 0 2 1 (by decide) (by decide) (by decide) h02
  by_cases h12 : a 1 * c 2 ^ 2 + a 2 * c 1 ^ 2 ≠ 0
  · exact pair 1 2 0 (by decide) (by decide) (by decide) h12
  -- If all three binary combinations are isotropic, their equations force all three pairings
  -- with `u` to vanish. The factor `2` is the reason characteristic two is excluded.
  have heq01 := not_ne_iff.mp h01
  have heq02 := not_ne_iff.mp h02
  have heq12 := not_ne_iff.mp h12
  have hzero : 2 * a 1 * a 2 * c 0 ^ 2 = 0 := by
    linear_combination a 2 * heq01 + a 1 * heq02 - a 0 * heq12
  have hc0 : c 0 = 0 := by
    have hcoeff : 2 * a 1 * a 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (two_ne_zero' K) (hvv 1)) (hvv 2)
    exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp hzero).resolve_left hcoeff)
  have hc1 : c 1 = 0 := by
    rw [hc0, zero_pow two_ne_zero, mul_zero, add_zero] at heq01
    exact (pow_eq_zero_iff two_ne_zero).mp ((mul_eq_zero.mp heq01).resolve_left (hvv 0))
  exact ⟨v 1, hvv 1, hc1, 0, hv (by decide : (0 : Fin 3) ≠ 1)⟩

end LinearMap.BilinForm
