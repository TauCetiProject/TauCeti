/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.LinearAlgebra.Basis.Basic
public import TauCeti.LinearAlgebra.Basis.Diagonal
public import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import TauCeti.LinearAlgebra.End.Aeval
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Invariant subspaces of an endomorphism diagonal in a basis

An endomorphism `f` of a module that is diagonal in a basis `b`, so `f (b i) = a i • b i`, scales
the `i`-th coordinate of every vector by the eigenvalue `a i`.  When the eigenvalues are pairwise
distinct, that is when `a` is injective, this pins down the invariant subspaces: an `f`-invariant
subspace contains every basis vector occurring in one of its elements, hence is spanned by the
basis vectors it contains, and a nonzero eigenvector of `f` is a multiple of a single basis
vector.  Neither is automatic for an operator with repeated eigenvalues.

The mechanism is that a coordinate of a vector `w` can be cleared without disturbing the others:
`f w - a j • w` again lies in any invariant subspace containing `w`, and its `k`-th coordinate is
`(a k - a j) * b.repr w k`, which vanishes at `k = j` and, by injectivity of `a`, at no other
index where `w` had a nonzero coordinate.  An induction on the number of nonzero coordinates then
strips a vector down to a single basis vector.

Mathlib records the neighbouring facts in eigenspace language: eigenspaces for distinct
eigenvalues are independent (`Module.End.eigenspaces_iSupIndep`), and eigenvectors for distinct
eigenvalues are linearly independent (`Module.End.eigenvectors_linearIndependent'`); neither says
what an invariant subspace looks like.  `TauCeti.iSup_inf_iInf_eigenspace_of_invariant` does cut
an invariant submodule out by eigenspaces, but for a commuting family over an algebraically
closed field, in finite dimension, and with semisimple restrictions.  A diagonalizing basis
carries all of that for free and in coordinates, which is the form used here: no finiteness, no
algebraic closedness, and the answer names the basis vectors involved.

## Main results

* `Module.Basis.repr_aeval_apply_of_apply_basis`: the coordinates of `q(f) w` are those of `w`
  scaled by the values of the polynomial `q` at the eigenvalues (the polynomial form of
  `Module.Basis.repr_apply_eq_mul_of_apply_eq_smul`).
* `Module.Basis.aeval_apply_eq_zero_iff_repr_mem_supported`: if the roots of `q` among the
  eigenvalues are those of the indices in `S`, then `q(f)` kills exactly the vectors supported
  on `S`.
* `Module.Basis.repr_eq_zero_of_weight_ne`: a joint eigenvector has zero coordinate at a basis
  vector of a different joint weight.
* `Module.Basis.self_mem_of_repr_ne_zero`, `Module.Basis.eq_span_self_mem`,
  `Module.Basis.self_mem_of_repr_ne_zero_of_forall`, and
  `Module.Basis.eq_span_self_mem_of_forall`: an invariant subspace (for a single diagonal
  endomorphism with distinct eigenvalues, or for a jointly diagonal family whose joint weights are
  pairwise distinct) contains every basis vector occurring in one of its elements, and is spanned
  by the basis vectors it contains.
* `Module.Basis.exists_apply_eq_and_mem_span_singleton`: a nonzero eigenvector of `f` is a
  multiple of a single basis vector, whose eigenvalue is its eigenvalue.
* `Module.Basis.iSup_eigenspace_eq_top` gives the spanning identity indexed by all scalars.
* `Module.Basis.mem_eigenspace_iff_of_apply_eq_smul` characterizes membership by vanishing of
  coordinates at other eigenvalues. `Module.Basis.pos_of_hasEigenvalue` transfers positivity of
  the diagonal entries to every eigenvalue.
* `Module.Basis.eigenspaceBasis` restricts a diagonalizing basis to the indices of a
  specified eigenvalue.
* `Module.Basis.eigenspace_eq_span_image` and `Module.Basis.finrank_eigenspace_eq_card`: with
  repeated eigenvalues allowed, the `μ`-eigenspace is spanned by the basis vectors of eigenvalue
  `μ`, and its dimension is their number.
* `Module.Basis.iInf_eigenspace_eq_span_image` and
  `Module.Basis.finrank_iInf_eigenspace_eq_natCard`: for a family of endomorphisms diagonal in the
  same basis, the joint eigenspace of joint eigenvalue `c` is spanned by the basis vectors of joint
  eigenvalue `c`, and its dimension is their number, with no finiteness assumption.
* `LinearMap.charpoly_eq_prod_of_apply_eq_smul`, `LinearMap.roots_charpoly_of_apply_eq_smul`: the
  characteristic polynomial of an endomorphism diagonal in a basis is `∏ i, (X - a i)`, with roots
  the eigenvalues `a i` counted with multiplicity; consequently a mapped sum over the roots is
  `∑ i, g (a i)` (`LinearMap.sum_map_roots_charpoly_of_apply_eq_smul`).
-/

public section

namespace TauCeti

variable {ι K V : Type*}

/-! ### The coordinates are scaled by the eigenvalues -/

section CommSemiring

variable [CommSemiring K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

open Polynomial in
/-- **A polynomial in an endomorphism diagonal in a basis scales the coordinates**: if
`f (b i) = a i • b i` for every `i`, then `q(f)` multiplies the `i`-th coordinate of every vector
by `q(a i)`. -/
theorem _root_.Module.Basis.repr_aeval_apply_of_apply_basis (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (q : K[X]) (w : V) (i : ι) :
    b.repr (aeval f q w) i = q.eval (a i) * b.repr w i := by
  let F := FunLike.evalLinearMap _ _ i ∘ₗ (b.repr : V →ₗ[K] ι →₀ K)
  have h : algebraMap K (Module.End K K) (a i) ∘ₗ F = F ∘ₗ f :=
    LinearMap.ext fun v ↦ by
      rw [LinearMap.comp_apply, Module.algebraMap_end_apply]
      simp [F, b.repr_apply_eq_mul_of_apply_eq_smul b hf]
  have hv := congr($(Module.End.aeval_comp_of_comp_eq h q) w)
  rw [aeval_algebraMap_apply_eq_algebraMap_eval, LinearMap.comp_apply,
    Module.algebraMap_end_apply] at hv
  simpa [F] using hv.symm

end CommSemiring

section IsCancelMulZero

variable {κ : Type*} [CommSemiring K] [IsCancelMulZero K] [AddCommMonoid V] [Module K V]
  {f : κ → Module.End K V} {a : ι → κ → K}

/-- A joint eigenvector has zero coordinate at every basis vector of a different joint weight,
when a family of endomorphisms is diagonal in the basis. -/
theorem _root_.Module.Basis.repr_eq_zero_of_weight_ne (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) {w : V} {c : κ → K}
    (hw : ∀ j, f j w = c j • w) {i : ι} (hi : a i ≠ c) : b.repr w i = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  have hcoord := b.repr_apply_eq_mul_of_apply_eq_smul b (g := f j) (w := fun k => a k j)
    (fun k => hf k j) w i
  rw [hw j, map_smul, smul_apply, smul_eq_mul] at hcoord
  by_contra hne
  exact hj (mul_right_cancel₀ hne hcoord).symm

end IsCancelMulZero

section NoZeroDivisors

variable [CommSemiring K] [NoZeroDivisors K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V}
  {a : ι → K}

open Polynomial in
/-- **The kernel of a polynomial in an endomorphism diagonal in a basis is a coordinate
subspace**: if the roots of `q` among the eigenvalues `a i` are exactly those with `i ∈ S`, then
`q(f)` kills exactly the vectors supported on `S`. -/
theorem _root_.Module.Basis.aeval_apply_eq_zero_iff_repr_mem_supported (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) {q : K[X]} {S : Set ι} (hq : ∀ i, q.eval (a i) = 0 ↔ i ∈ S)
    (w : V) : aeval f q w = 0 ↔ b.repr w ∈ Finsupp.supported K K S := by
  rw [← b.repr.map_eq_zero_iff, Finsupp.mem_supported', Finsupp.ext_iff]
  simp only [b.repr_aeval_apply_of_apply_basis hf, FunLike.coe_zero, Pi.zero_apply, mul_eq_zero,
    hq, or_iff_not_imp_left]

end NoZeroDivisors

/-! ### Invariant subspaces are spanned by basis vectors -/

section CoordinateSubtraction

variable [CommRing K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}

/-- **Clearing a coordinate**: subtracting from `f w` the multiple `a j • w` kills the `j`-th
coordinate and multiplies the `k`-th one by `a k - a j`. -/
private theorem repr_sub_smul_apply (b : Module.Basis ι K V) (hf : ∀ i, f (b i) = a i • b i)
    (w : V) (j k : ι) :
    b.repr (f w - a j • w) k = (a k - a j) * b.repr w k := by
  rw [map_sub, map_smul, sub_apply, smul_apply,
    b.repr_apply_eq_mul_of_apply_eq_smul b hf, smul_eq_mul, sub_mul]

/-- The cleared vector has strictly smaller support: it loses the `j`-th coordinate and gains
none. -/
private theorem support_repr_sub_smul_subset [DecidableEq ι] (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (w : V) (j : ι) :
    (b.repr (f w - a j • w)).support ⊆ (b.repr w).support.erase j := by
  intro k hk
  have hk0 : b.repr (f w - a j • w) k ≠ 0 := Finsupp.mem_support_iff.1 hk
  rw [repr_sub_smul_apply b hf w j k] at hk0
  refine Finset.mem_erase.2 ⟨?_, Finsupp.mem_support_iff.2 (right_ne_zero_of_mul hk0)⟩
  rintro rfl
  exact hk0 (by rw [sub_self, zero_mul])

/-- The eigenspaces indexed by an eigenbasis span the whole module. -/
theorem _root_.Module.End.iSup_eigenspace_eq_top_of_basis
    (b : Module.Basis ι K V)
    {d : ι → K} (hb : ∀ i, f (b i) = d i • b i) :
    (⨆ i, Module.End.eigenspace f (d i)) = ⊤ := by
  rw [← top_le_iff, ← b.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact (le_iSup (fun i ↦ Module.End.eigenspace f (d i)) i)
    (Module.End.mem_eigenspace_iff.mpr (hb i))

end CoordinateSubtraction

section Family

variable {κ : Type*} [Field K] [AddCommGroup V] [Module K V] {f : κ → V →ₗ[K] V}
  {a : ι → κ → K} {W : Submodule K V}

private theorem self_mem_aux (b : Module.Basis ι K V) (hf : ∀ i j, f j (b i) = a i j • b i)
    (ha : Function.Injective a) (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) :
    ∀ (n : ℕ) (w : V), w ∈ W → (b.repr w).support.card ≤ n →
      ∀ i : ι, b.repr w i ≠ 0 → b i ∈ W := by
  classical
  intro n
  induction n with
  | zero =>
    intro w _ hcard i hi
    have hsupp : (b.repr w).support = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)
    exact absurd (Finsupp.notMem_support_iff.1 (by rw [hsupp]; exact Finset.notMem_empty i)) hi
  | succ n ih =>
    intro w hw hcard i hi
    by_cases hsub : (b.repr w).support ⊆ {i}
    · -- the `i`-th coordinate is the only nonzero one, so `b i` is a multiple of `w`;
      -- naming that coordinate keeps it from being rewritten along with `w` below
      set c := b.repr w i
      have hmem : c⁻¹ • w ∈ W := W.smul_mem _ hw
      rwa [b.eq_smul_of_repr_support_subset_singleton hsub, smul_smul, inv_mul_cancel₀ hi,
        one_smul] at hmem
    · -- otherwise some other coordinate `j` is nonzero, and can be cleared using an index `t`
      -- at which the joint weights `a j` and `a i` differ
      obtain ⟨j, hjs, hji⟩ := Finset.not_subset.1 hsub
      have hjne : j ≠ i := fun h => hji (Finset.mem_singleton.2 h)
      obtain ⟨t, ht⟩ := Function.ne_iff.1 (ha.ne hjne)
      have hmem : f t w - a j t • w ∈ W := W.sub_mem (hW t w hw) (W.smul_mem _ hw)
      have hcard' : (b.repr (f t w - a j t • w)).support.card ≤ n := by
        have hle := Finset.card_le_card (support_repr_sub_smul_subset b (fun k => hf k t) w j)
        rw [Finset.card_erase_of_mem hjs] at hle
        have hpos : 0 < (b.repr w).support.card := Finset.card_pos.2 ⟨j, hjs⟩
        omega
      refine ih _ hmem hcard' i ?_
      rw [repr_sub_smul_apply b (fun k => hf k t) w j i]
      exact mul_ne_zero (sub_ne_zero.2 ht.symm) hi

/-- **An invariant subspace for a jointly diagonal family contains every basis vector occurring in
one of its elements**, when the joint weights `a : ι → κ → K` are pairwise distinct: any two
distinct basis indices are separated by at least one operator in the family, so extra coordinates
can be cleared one at a time. -/
theorem _root_.Module.Basis.self_mem_of_repr_ne_zero_of_forall (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) (ha : Function.Injective a)
    (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) {w : V} (hw : w ∈ W) {i : ι} (hi : b.repr w i ≠ 0) :
    b i ∈ W :=
  self_mem_aux b hf ha hW _ w hw le_rfl i hi

/-- **An invariant subspace for a jointly diagonal family is spanned by the basis vectors it
contains**, when the joint weights `a : ι → κ → K` are pairwise distinct. -/
theorem _root_.Module.Basis.eq_span_self_mem_of_forall (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) (ha : Function.Injective a)
    (hW : ∀ j, ∀ v ∈ W, f j v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} := by
  refine le_antisymm (fun w hw => ?_) (Submodule.span_le.2 ?_)
  · rw [← b.linearCombination_repr w, Finsupp.linearCombination_apply, Finsupp.sum]
    refine Submodule.sum_mem _ fun k hk => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨k, rfl, b.self_mem_of_repr_ne_zero_of_forall hf ha hW hw (Finsupp.mem_support_iff.1 hk)⟩)
  · rintro v ⟨-, -, hv⟩
    exact hv

end Family

section Field

variable [Field K] [AddCommGroup V] [Module K V] {f : V →ₗ[K] V} {a : ι → K}
  {W : Submodule K V}

/-- **An invariant subspace contains every basis vector occurring in one of its elements**, when
the endomorphism is diagonal in the basis with pairwise distinct eigenvalues: the coordinates of
an element can then be separated by repeatedly clearing one of them. -/
theorem _root_.Module.Basis.self_mem_of_repr_ne_zero (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) {w : V}
    (hw : w ∈ W) {i : ι} (hi : b.repr w i ≠ 0) : b i ∈ W :=
  b.self_mem_of_repr_ne_zero_of_forall (κ := Unit) (f := fun _ => f) (a := fun i _ => a i)
    (fun i _ => hf i) (fun _ _ h => ha (congr_fun h ())) (fun _ => hW) hw hi

/-- **An invariant subspace is spanned by the basis vectors it contains**, when the endomorphism
is diagonal in the basis with pairwise distinct eigenvalues. -/
theorem _root_.Module.Basis.eq_span_self_mem (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) (hW : ∀ v ∈ W, f v ∈ W) :
    W = Submodule.span K {v | ∃ i : ι, b i = v ∧ v ∈ W} :=
  b.eq_span_self_mem_of_forall (κ := Unit) (f := fun _ => f) (a := fun i _ => a i)
    (fun i _ => hf i) (fun _ _ h => ha (congr_fun h ())) (fun _ => hW)

end Field

/-! ### Eigenvectors are multiples of basis vectors -/

section CancelMulZero

variable [CommSemiring K] [IsCancelMulZero K] [AddCommMonoid V] [Module K V] {f : V →ₗ[K] V}
  {a : ι → K}

/-- **A nonzero eigenvector is a multiple of a single basis vector**, when the endomorphism is
diagonal in the basis with pairwise distinct eigenvalues, and its eigenvalue is the eigenvalue of
that basis vector. -/
theorem _root_.Module.Basis.exists_apply_eq_and_mem_span_singleton (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (ha : Function.Injective a) {w : V} (hw : w ≠ 0) {c : K}
    (hfw : f w = c • w) : ∃ i : ι, a i = c ∧ w ∈ Submodule.span K {b i} := by
  classical
  have hcoord : ∀ k : ι, a k * b.repr w k = c * b.repr w k := by
    intro k
    rw [← b.repr_apply_eq_mul_of_apply_eq_smul b hf, hfw, map_smul, smul_apply,
      smul_eq_mul]
  have hrne : b.repr w ≠ 0 := fun h => hw (b.repr.map_eq_zero_iff.1 h)
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 hrne
  rw [FunLike.coe_zero, Pi.zero_apply] at hi
  have hci : a i = c := mul_right_cancel₀ hi (hcoord i)
  refine ⟨i, hci, ?_⟩
  have hsupp : (b.repr w).support ⊆ {i} := fun k hk =>
    Finset.mem_singleton.2
      (ha ((mul_right_cancel₀ (Finsupp.mem_support_iff.1 hk) (hcoord k)).trans hci.symm))
  rw [b.eq_smul_of_repr_support_subset_singleton hsupp]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end CancelMulZero

/-! ### Eigenspaces are coordinate subspaces -/

section Eigenspace

variable [CommRing K] [AddCommGroup V] [Module K V] {f : Module.End K V}
  {a : ι → K}

/-- If a basis diagonalizes an endomorphism, its eigenspaces span the module. -/
theorem _root_.Module.Basis.iSup_eigenspace_eq_top (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) : (⨆ r : K, Module.End.eigenspace f r) = ⊤ :=
  (Submodule.eq_top_iff_forall_basis_mem b).mpr fun i ↦
    Submodule.mem_iSup_of_mem (a i) (Module.End.mem_eigenspace_iff.mpr (hf i))

variable [IsCancelMulZero K]

/-- **The joint eigenspaces of a family of endomorphisms diagonal in a basis are coordinate
subspaces**: if `f j (b i) = a i j • b i`, the joint eigenspace `⨅ j, (f j).eigenspace (c j)` is
spanned by the basis vectors of joint eigenvalue `c`. The joint eigenvalues need not be pairwise
distinct. -/
theorem _root_.Module.Basis.iInf_eigenspace_eq_span_image {κ : Type*} {f : κ → Module.End K V}
    {a : ι → κ → K} (b : Module.Basis ι K V) (hf : ∀ i j, f j (b i) = a i j • b i) (c : κ → K) :
    ⨅ j, (f j).eigenspace (c j) = Submodule.span K (b '' {i | a i = c}) := by
  refine le_antisymm (fun w hw => b.mem_span_image.mpr fun i hi => ?_) (Submodule.span_le.mpr ?_)
  · by_contra hic
    refine Finsupp.mem_support_iff.mp hi (b.repr_eq_zero_of_weight_ne hf (fun j => ?_) hic)
    exact Module.End.mem_eigenspace_iff.mp (Submodule.mem_iInf _ |>.mp hw j)
  · rintro _ ⟨i, hi, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun j => ?_
    rw [Module.End.mem_eigenspace_iff, hf i j, Set.mem_ofPred_eq.mp hi]

/-- **The joint eigenspace dimensions of a family of endomorphisms diagonal in a basis count basis
vectors**: if `f j (b i) = a i j • b i`, the joint eigenspace `⨅ j, (f j).eigenspace (c j)` has
dimension the number of basis vectors of joint eigenvalue `c`. When there are infinitely many such
basis vectors both sides are `0`. -/
theorem _root_.Module.Basis.finrank_iInf_eigenspace_eq_natCard [Nontrivial K] {κ : Type*}
    {f : κ → Module.End K V} {a : ι → κ → K} (b : Module.Basis ι K V)
    (hf : ∀ i j, f j (b i) = a i j • b i) (c : κ → K) :
    Module.finrank K ↥(⨅ j, (f j).eigenspace (c j)) = Nat.card {i // a i = c} := by
  have hli : LinearIndependent K (b ∘ ((↑) : {i // a i = c} → ι)) :=
    b.linearIndependent.comp _ Subtype.val_injective
  rw [b.iInf_eigenspace_eq_span_image hf c, ← Subtype.range_coe_subtype, ← Set.range_comp,
    Module.finrank, rank_span hli]
  exact Nat.card_range_of_injective hli.injective

/-- **The eigenspaces of an endomorphism diagonal in a basis are coordinate subspaces**: the
`μ`-eigenspace is spanned by the basis vectors of eigenvalue `μ`. The eigenvalues need not be
pairwise distinct. -/
theorem _root_.Module.Basis.eigenspace_eq_span_image (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (μ : K) :
    f.eigenspace μ = Submodule.span K (b '' {i | a i = μ}) := by
  simpa [funext_iff] using b.iInf_eigenspace_eq_span_image (κ := Unit) (f := fun _ => f)
    (a := fun i _ => a i) (fun i _ => hf i) fun _ => μ

/-- Restrict a basis of eigenvectors to those having eigenvalue `μ`. -/
noncomputable def _root_.Module.Basis.eigenspaceBasis (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (μ : K) : Module.Basis {i // a i = μ} K (f.eigenspace μ) :=
  Module.Basis.ofSpanEq (b.linearIndependent.comp _ Subtype.val_injective) (by
    rw [Set.range_comp, Subtype.range_coe_subtype, b.eigenspace_eq_span_image hf])

/-- The restricted basis has the same vectors as the original basis at the selected indices. -/
@[simp]
theorem _root_.Module.Basis.coe_eigenspaceBasis (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (μ : K) (i : {i // a i = μ}) :
    (b.eigenspaceBasis hf μ i : V) = b i := by
  simp [Module.Basis.eigenspaceBasis]

/-- Coordinates in the restricted basis are the original coordinates at the selected indices. -/
@[simp]
theorem _root_.Module.Basis.eigenspaceBasis_repr_apply (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (μ : K) (x : f.eigenspace μ) (i : {i // a i = μ}) :
    (b.eigenspaceBasis hf μ).repr x i = b.repr x.val i.val := by
  classical
  let B := b.eigenspaceBasis hf μ
  have h : FunLike.evalLinearMap K ({i // a i = μ} →₀ K) i ∘ₗ B.repr.toLinearMap =
      FunLike.evalLinearMap K (ι →₀ K) i.val ∘ₗ b.repr.toLinearMap ∘ₗ
        (f.eigenspace μ).subtype := by
    apply B.ext
    intro j
    change B.repr (B j) i = b.repr (b.eigenspaceBasis hf μ j : V) i.val
    simp [Module.Basis.repr_self, Finsupp.single_apply, Subtype.ext_iff]
  exact DFunLike.congr_fun h x

/-- A vector belongs to the eigenspace of `r` if and only if its coordinates
at all other eigenvalues vanish. -/
theorem _root_.Module.Basis.mem_eigenspace_iff_of_apply_eq_smul (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) {r : K} {x : V} :
    x ∈ f.eigenspace r ↔ ∀ i, a i ≠ r → b.repr x i = 0 := by
  rw [b.eigenspace_eq_span_image hf, b.mem_span_image]
  simp [Set.subset_def, not_imp_comm]

/-- If each basis vector has positive weight, every eigenvalue is positive. -/
theorem _root_.Module.Basis.pos_of_hasEigenvalue [LT K] (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (hpos : ∀ i, 0 < a i)
    (r : K) (hr : f.HasEigenvalue r) : 0 < r := by
  obtain ⟨x, hx⟩ := hr.exists_hasEigenvector
  obtain ⟨he, hne⟩ := Module.End.hasEigenvector_iff.mp hx
  by_contra h
  apply hne
  refine b.forall_coord_eq_zero_iff.mp fun i ↦ ?_
  apply (b.mem_eigenspace_iff_of_apply_eq_smul hf).mp he i
  intro hi
  exact h (hi ▸ hpos i)

/-- **The eigenspace dimensions of an endomorphism diagonal in a basis count basis vectors**: the
`μ`-eigenspace has dimension the number of basis vectors of eigenvalue `μ`. When there are
infinitely many such basis vectors both sides are `0`. -/
theorem _root_.Module.Basis.finrank_eigenspace_eq_card [Nontrivial K] (b : Module.Basis ι K V)
    (hf : ∀ i, f (b i) = a i • b i) (μ : K) :
    Module.finrank K (f.eigenspace μ) = Nat.card {i // a i = μ} := by
  have h := b.finrank_iInf_eigenspace_eq_natCard (κ := Unit) (f := fun _ => f)
    (a := fun i _ => a i) (fun i _ => hf i) fun _ => μ
  simp only [funext_iff, forall_const] at h
  rwa [iInf_const] at h

end Eigenspace

end TauCeti

namespace LinearMap

open Polynomial

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Module.Free R M]
  [Module.Finite R M] [Fintype ι]

/-- The characteristic polynomial of an endomorphism diagonal in a basis `b`, with
`f (b i) = d i • b i`, is `∏ i, (X - d i)`. -/
theorem charpoly_eq_prod_of_apply_eq_smul {f : M →ₗ[R] M} (b : Module.Basis ι R M) {d : ι → R}
    (hf : ∀ i, f (b i) = d i • b i) : f.charpoly = ∏ i, (X - C (d i)) := by
  classical
  rw [← f.charpoly_toMatrix b, (b.toMatrix_eq_diagonal_iff b f d).2 hf, Matrix.charpoly_diagonal]

/-- The roots of the characteristic polynomial of an endomorphism diagonal in a basis `b`, with
`f (b i) = d i • b i`, are the `d i`, counted with multiplicity. -/
theorem roots_charpoly_of_apply_eq_smul [IsDomain R] {f : M →ₗ[R] M} (b : Module.Basis ι R M)
    {d : ι → R} (hf : ∀ i, f (b i) = d i • b i) :
    f.charpoly.roots = Finset.univ.val.map d := by
  rw [charpoly_eq_prod_of_apply_eq_smul b hf, roots_prod_X_sub_C_map]

/-- Mapping the characteristic roots of an endomorphism diagonal in a basis `b`, with
`f (b i) = d i • b i`, into an additive monoid and summing gives `∑ i, g (d i)`. -/
theorem sum_map_roots_charpoly_of_apply_eq_smul [IsDomain R] {N : Type*} [AddCommMonoid N]
    {f : M →ₗ[R] M} (b : Module.Basis ι R M) {d : ι → R} (hf : ∀ i, f (b i) = d i • b i)
    (g : R → N) : (f.charpoly.roots.map g).sum = ∑ i, g (d i) := by
  rw [roots_charpoly_of_apply_eq_smul b hf, Multiset.map_map, Function.comp_def,
    Finset.sum_map_val]

end LinearMap
