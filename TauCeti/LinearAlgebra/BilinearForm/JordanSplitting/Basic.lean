/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.RingTheory.Finiteness.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Modular
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.Algebra.Module.Submodule.Finite
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Nakayama
import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
import TauCeti.LinearAlgebra.BilinearForm.Orthogonal
import TauCeti.LinearAlgebra.BilinearForm.Restrict
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.LinearAlgebra.PerfectPairing.Basis
import TauCeti.LinearAlgebra.SesquilinearForm.TorsionFree
import TauCeti.LinearAlgebra.Submodule.Compl
import TauCeti.Order.SupIndep

/-!
# Jordan splittings over a discrete valuation ring

Let `R` be a discrete valuation ring with uniformizer `π`. A **Jordan splitting** of a bilinear
form `B` on an `R`-module `M` is a decomposition `M = ⊕_i N_i` into pairwise orthogonal
submodules such that the restriction of `B` to `N_i` is `π ^ i`-modular: `π ^ i` times a perfect
pairing (`LinearMap.BilinForm.IsJordanSplitting`). Thus each `N_i` carries the form `π ^ i • C_i`
for a perfect pairing `C_i`; this is the Jordan decomposition of O'Meara 91C.

The main result is that every nondegenerate symmetric bilinear form on a finite module has
a Jordan splitting (`LinearMap.BilinForm.IsSymm.exists_isJordanSplitting`). The constituents
separate the form into its valuation scales, reducing its analysis to perfect pairings at each
scale. This decomposition supports the local analysis and classification of integral forms,
including the dyadic case, for instance `R = ℤ_2`, where constituents need not be diagonalizable.

A Jordan splitting is not unique, but the ranks of its constituents are invariants of the form
(`LinearMap.BilinForm.IsJordanSplitting.finrank_eq`), and hence of its isometry class
(`LinearMap.BilinForm.IsJordanSplitting.finrank_eq_of_equivalent`). This holds over every local
domain `R` and every nonzero non-unit `π`, in particular at the dyadic prime. The vectors `x` with
`π ^ j ∣ B x y` for all `y` are, modulo `π M`, exactly the sums of vectors of the constituents of
index at least `j`. By Nakayama's lemma the sum of these constituents therefore has the same rank
for any two splittings, and the rank of the `j`-th constituent is a difference of two such ranks.

On these vectors `x`, the form `B` agrees modulo `π ^ (j + 1)` with its values on the images under
a linear retraction of `M` onto the constituent `N j`
(`LinearMap.BilinForm.IsJordanSplitting.exists_pow_succ_dvd_sub`): the form `π ^ (-j) B` modulo `π`
factors through the residue form of the unimodular rescaling of `N j`. Comparing two splittings
through these retractions shows that their unimodular rescalings at each index have the same
residue forms, which reduces the isometry of their constituents to that of these rescalings
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_of_forall_unimodular`).
For symmetric forms on finite free modules over a Henselian local domain with finite residue field
and two invertible, this decides their isometry class
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_of_equivalent` in
`TauCeti.LinearAlgebra.BilinearForm.Henselian`). Without the Henselian hypothesis it fails: over
`ℤ` localized at `3`, the rank-one forms `⟨1⟩` and `⟨7⟩` have the same residue form but are not
isometric.

When the neighbouring constituents `N (j - 1)` and `N (j + 1)` are even at their own scales, the
self-pairings `B x x` of these vectors also agree with those of their images under the retraction
modulo `π ^ (j + 2)`. At `π = 2` this is the extra precision that decides the isometry class of a
dyadic constituent of type II between constituents of type II
(`LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_of_equivalent_of_even` in
`TauCeti.LinearAlgebra.BilinearForm.Even.Henselian`).

## Main definitions

* `LinearMap.BilinForm.IsJordanSplitting`: a family `N : ℕ → Submodule R M` is a Jordan splitting
  of `B` with respect to `π`.
* `LinearMap.BilinForm.IsJordanSplitting.ranks`: the finitely supported ranks of the
  constituents of a Jordan splitting.
* `LinearMap.BilinForm.IsJordanSplitting.constituentForm`: the unimodular rescaling of a
  constituent, unique when `π` is a non-zero-divisor
  (`LinearMap.BilinForm.IsJordanSplitting.eq_constituentForm_iff`).

## Main results

* `LinearMap.BilinForm.IsJordanSplitting.hasFiniteSupport`,
  `LinearMap.BilinForm.IsJordanSplitting.finite_support_finrank`: a finitely generated module has
  only finitely many nonzero Jordan constituents, hence only finitely many of nonzero rank.
* `LinearMap.BilinForm.IsModular.ranks_isJordanSplitting`: a `π ^ i`-modular form, split as a
  single constituent, has all its rank at scale `π ^ i`.
* `LinearMap.BilinForm.IsSymm.exists_isJordanSplitting`: Jordan splittings exist.
* `LinearMap.BilinForm.IsJordanSplitting.finite_of_finrank_eq`: equal constituent ranks transfer
  finite generation to a splitting with finite free constituents.
* `LinearMap.BilinForm.IsJordanSplitting.equivalent_of_forall_exists_equivalent_restrict`:
  prefixwise matching and equal constituent ranks imply isometry.
* `LinearMap.BilinForm.IsJordanSplitting.finrank_eq`: any two Jordan splittings have constituents
  of equal rank.
* `LinearMap.BilinForm.IsJordanSplitting.finrank_eq_of_equivalent`: the ranks of the constituents
  are invariants of the isometry class of the form.
* `LinearMap.BilinForm.IsJordanSplitting.finite`, `LinearMap.BilinForm.IsJordanSplitting.free`:
  the constituents of a Jordan splitting of a finite module are finite, and over a local ring the
  constituents of a Jordan splitting of a finite flat module are free.
* `LinearMap.BilinForm.IsJordanSplitting.finrank_biSup_Iic`: the rank of the sum of the
  constituents of index at most `j` is the sum of their ranks.
* `LinearMap.BilinForm.IsJordanSplitting.mem_support_ranks_iff`,
  `LinearMap.BilinForm.IsJordanSplitting.degree_ranks_eq_finrank`: the constituents of nonzero rank
  are the nonzero constituents, and the ranks add up to the rank of the module.
* `LinearMap.BilinForm.IsJordanSplitting.exists_pow_succ_dvd_sub`: on the vectors pairing into
  `π ^ j R`, the form is congruent modulo `π ^ (j + 1)` to its pullback along a linear retraction
  of the module onto the `j`-th constituent, and between neighbours even at their own scales its
  self-pairings are congruent modulo `π ^ (j + 2)`.
* `LinearMap.BilinForm.IsJordanSplitting.equivalent_restrict_of_forall_unimodular`: through these
  congruences, the isometry of two constituents of isometric forms reduces to that of their
  unimodular rescalings.
* `LinearMap.BilinForm.IsJordanSplitting.isCompl_biSup_Iic_biSup_Ici`: the constituents of index
  at most `j` and those of index above `j` span complementary submodules.
* `LinearMap.BilinForm.IsJordanSplitting.pow_succ_dvd_sub_apply_projectionOnto` and
  `LinearMap.BilinForm.IsJordanSplitting.two_mul_pow_succ_dvd_sub_apply_projectionOnto`: projecting
  to the constituents of index at most `j` preserves the form modulo `π ^ (j + 1)`, and the
  self-pairings modulo `2 * π ^ (j + 1)` when `2 ∣ π` and the constituent of index `j + 1` is even
  at its own scale.
* `LinearMap.BilinForm.IsJordanSplitting.exists_basis_restrict_biSup_Iic`: the constituents of
  index at most `j` have a Gram matrix `G` and a symmetric `H` with `G * H = π ^ j • 1`.

## References

* O. T. O'Meara, *Introduction to Quadratic Forms*, §91C, for Jordan splittings, and 91:9, for
  the invariance of the ranks of their constituents.
* J. W. S. Cassels, *Rational Quadratic Forms*, Chapter 8, Lemma 4.1 and Theorem 4.1.
-/

public section

namespace LinearMap.BilinForm

open LinearMap (BilinForm)
open Module

section Basic

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {B : BilinForm R M}

/-- A family `N` of submodules is a **Jordan splitting** of `B` with respect to `π` when `M` is
the internal direct sum of the `N i`, these are pairwise orthogonal, and the restriction of `B`
to `N i` is `π ^ i`-modular. -/
structure IsJordanSplitting (B : BilinForm R M) (π : R) (N : ℕ → Submodule R M) : Prop where
  /-- The module is the internal direct sum of the constituents. -/
  isInternal : DirectSum.IsInternal N
  /-- Distinct constituents are orthogonal. -/
  apply_eq_zero : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0
  /-- The `i`-th constituent is `π ^ i`-modular. -/
  isModular : ∀ i, (B.restrict (N i)).IsModular (π ^ i)

/-- The same splitting works for the transposed form. -/
theorem IsJordanSplitting.flip {π : R} {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) :
    B.flip.IsJordanSplitting π N :=
  ⟨h.isInternal, fun i j hij x hx y hy ↦ h.apply_eq_zero j i hij.symm y hy x hx,
    fun i ↦ by rw [← flip_restrict]; exact (h.isModular i).flip⟩

/-- A Jordan splitting is transported by a linear equivalence, mapping every constituent. -/
theorem IsJordanSplitting.congr {M' : Type*} [AddCommMonoid M'] [Module R M'] {π : R}
    {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) (e : M ≃ₗ[R] M') :
    (congr e B).IsJordanSplitting π (fun i ↦ (N i).map e.toLinearMap) := by
  let eN (i : ℕ) := e.submoduleMap (N i)
  refine ⟨h.isInternal.map_linearEquiv e, ?_, ?_⟩
  · intro i j hij x hx y hy
    obtain ⟨x, hxN, rfl⟩ := Submodule.mem_map.mp hx
    obtain ⟨y, hyN, rfl⟩ := Submodule.mem_map.mp hy
    simpa using h.apply_eq_zero i j hij x hxN y hyN
  · intro i
    have hi : LinearMap.BilinForm.congr (eN i) (B.restrict (N i)) =
        (LinearMap.BilinForm.congr e B).restrict ((N i).map e.toLinearMap) := by
      ext x y
      obtain ⟨x, rfl⟩ := (eN i).surjective x
      obtain ⟨y, rfl⟩ := (eN i).surjective y
      simp [eN]
    rw [← hi]
    exact (h.isModular i).congr (eN i)

/-- Jordan splitting is invariant under a linear equivalence of the underlying module. -/
@[simp]
theorem isJordanSplitting_congr_iff {M' : Type*} [AddCommMonoid M'] [Module R M'] {π : R}
    {N : ℕ → Submodule R M} (e : M ≃ₗ[R] M') :
    (congr e B).IsJordanSplitting π (fun i ↦ (N i).map e.toLinearMap) ↔
      B.IsJordanSplitting π N :=
  ⟨fun h ↦ by
    simpa only [congr_congr, e.self_trans_symm, congr_refl, LinearEquiv.refl_apply,
      ← Submodule.map_comp, e.symm_comp, Submodule.map_id] using h.congr e.symm,
    fun h ↦ h.congr e⟩

/-- A Jordan splitting is transported along an isometry, mapping every constituent. -/
theorem IsJordanSplitting.map_isometryEquiv {M' : Type*} [AddCommMonoid M'] [Module R M']
    {B' : BilinForm R M'} {π : R} {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N)
    (e : B.IsometryEquiv B') :
    B'.IsJordanSplitting π (fun i ↦ (N i).map e.toLinearEquiv.toLinearMap) := by
  have he : LinearMap.BilinForm.congr e.toLinearEquiv B = B' := LinearMap.ext₂ fun x y ↦ by
    obtain ⟨x, rfl⟩ := e.toLinearEquiv.surjective x
    obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective y
    rw [congr_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    exact (e.map_app y x).symm
  have h' := h.congr e.toLinearEquiv
  rwa [he] at h'

/-- Every value of `B` at a vector of the constituent `N i` of a Jordan splitting is divisible by
`π ^ i`. -/
theorem IsJordanSplitting.pow_dvd_apply {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) {i : ℕ} {x : M} (hx : x ∈ N i) (y : M) : π ^ i ∣ B x y := by
  induction y using h.isInternal.induction with
  | zero => simp
  | add y z hy hz => simpa only [map_add] using dvd_add hy hz
  | mem k y hy =>
    by_cases hik : i = k
    · subst hik
      simpa using (h.isModular i).dvd ⟨x, hx⟩ ⟨y, hy⟩
    · rw [h.apply_eq_zero i k hik x hx y hy]
      exact dvd_zero _

/-- The vectors of the constituents of index at least `j` of a Jordan splitting pair into
`π ^ j R`. -/
theorem IsJordanSplitting.pow_dvd_apply_of_mem_biSup {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) {j : ℕ} {x : M} (hx : x ∈ ⨆ i ∈ Set.Ici j, N i) (y : M) :
    π ^ j ∣ B x y := by
  have hle : ⨆ i ∈ Set.Ici j, N i ≤ ⨅ y, Submodule.comap (B.flip y) (Ideal.span {π ^ j}) :=
    iSup₂_le fun i hi x hx ↦ Submodule.mem_iInf _ |>.mpr fun y ↦ by
      simpa [Ideal.mem_span_singleton] using (pow_dvd_pow π hi).trans (h.pow_dvd_apply hx y)
  simpa [Ideal.mem_span_singleton] using Submodule.mem_iInf _ |>.mp (hle hx) y

/-- Pairing a recomposed vector with the `i`-th constituent only sees its `i`-th component. -/
theorem IsJordanSplitting.apply_dfinsuppSum {π : R} {N : ℕ → Submodule R M}
    [∀ i (x : N i), Decidable (x ≠ 0)]
    (h : B.IsJordanSplitting π N) (f : Π₀ i, N i) (i : ℕ) (y : N i) :
    B (f.sum fun _ z ↦ (z : M)) y = B (f i) y := by
  classical
  rw [DFinsupp.sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_single i
    (fun k _ hki ↦ h.apply_eq_zero k i hki _ (f k).property y y.property) ?_
  intro hi
  rw [DFinsupp.notMem_support_iff.mp hi, ZeroMemClass.coe_zero, map_zero, LinearMap.zero_apply]

/-- A Jordan splitting of a finitely generated module has finitely many nonzero constituents. -/
theorem IsJordanSplitting.hasFiniteSupport [Module.Finite R M] {π : R}
    {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) : {i | N i ≠ ⊥}.Finite := by
  exact h.isInternal.submodule_iSupIndep.finite_ne_bot_of_fg
    (by rw [h.isInternal.submodule_iSup_eq_top]; exact Module.Finite.fg_top)

/-- A Jordan splitting of a finitely generated module has finitely many constituents of nonzero
rank. -/
theorem IsJordanSplitting.finite_support_finrank [Nontrivial R] [Module.Finite R M] {π : R}
    {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) :
    (Function.support fun i ↦ finrank R (N i)).Finite :=
  h.hasFiniteSupport.subset fun i hi hbot ↦ by
    rw [Function.mem_support, hbot, finrank_bot] at hi
    exact hi rfl

/-- **The ranks of the constituents of a Jordan splitting**, as a finitely supported function:
its value at `i` is the rank of the constituent `N i` of scale `π ^ i`. -/
noncomputable def IsJordanSplitting.ranks [Nontrivial R] [Module.Finite R M] {π : R}
    {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) : ℕ →₀ ℕ :=
  Finsupp.ofSupportFinite (fun i ↦ finrank R (N i)) h.finite_support_finrank

/-- The rank of the constituent of scale `π ^ i` is the value of the ranks at `i`. -/
@[simp]
theorem IsJordanSplitting.ranks_apply [Nontrivial R] [Module.Finite R M] {π : R}
    {N : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) (i : ℕ) :
    h.ranks i = finrank R (N i) := by
  rw [ranks, Finsupp.ofSupportFinite_coe]

/-- The **unimodular rescaling** of the `i`-th constituent of a Jordan splitting: a perfect
pairing `h.constituentForm i` with `π ^ i • h.constituentForm i = B.restrict (N i)`. It is the
unique such form when `π` is a non-zero-divisor
(`LinearMap.BilinForm.IsJordanSplitting.eq_constituentForm_iff`). -/
noncomputable def IsJordanSplitting.constituentForm {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) (i : ℕ) : BilinForm R (N i) :=
  (isModular_def.mp (h.isModular i)).choose

/-- The `i`-th constituent form rescales by `π ^ i` to `B.restrict (N i)`. -/
theorem IsJordanSplitting.pow_smul_constituentForm {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) (i : ℕ) : π ^ i • h.constituentForm i = B.restrict (N i) :=
  (isModular_def.mp (h.isModular i)).choose_spec.1

/-- The constituent form of a Jordan splitting is a perfect pairing. -/
theorem IsJordanSplitting.isPerfPair_constituentForm {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) (i : ℕ) : (h.constituentForm i).IsPerfPair :=
  (isModular_def.mp (h.isModular i)).choose_spec.2

end Basic

section Modular

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

/-- When `π` is a non-zero-divisor, the constituent form is the only rescaling: `C` equals
`h.constituentForm i` if and only if `π ^ i • C = B.restrict (N i)`. -/
theorem IsJordanSplitting.eq_constituentForm_iff {π : R} {N : ℕ → Submodule R M}
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) {i : ℕ}
    {C : BilinForm R (N i)} : π ^ i • C = B.restrict (N i) ↔ C = h.constituentForm i :=
  ⟨fun hC ↦ eq_of_smul_eq (isRegular_iff_mem_nonZeroDivisors.mpr (pow_mem hπ i)).left hC
      (h.pow_smul_constituentForm i),
    fun hC ↦ hC ▸ h.pow_smul_constituentForm i⟩

/-- **A modular form is its own Jordan splitting.** A `π ^ i`-modular form has the Jordan
splitting whose constituent of index `i` is the whole module and whose other constituents are
zero. -/
theorem IsModular.isJordanSplitting {π : R} {i : ℕ} (h : B.IsModular (π ^ i)) :
    B.IsJordanSplitting π fun j ↦ if j = i then ⊤ else ⊥ where
  isInternal := by
    refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
      (fun j ↦ if j = i then ⊤ else ⊥)).mpr ⟨fun j ↦ ?_, eq_top_iff.mpr (le_iSup_of_le i ?_)⟩
    swap
    · simp
    by_cases hj : j = i
    · subst hj
      refine disjoint_bot_right.mono_right (iSup₂_le fun k hk ↦ ?_)
      simp [hk]
    · simp [hj]
  apply_eq_zero j k hjk x hx y hy := by
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_right (Ne.symm hjk), Submodule.mem_bot] at hy
      simp [hy]
    · rw [ite_eq_right hj, Submodule.mem_bot] at hx
      simp [hx]
  isModular j := by
    by_cases hj : j = i
    · subst hj
      rw [ite_eq_left rfl]
      have he : B.restrict ⊤ =
          LinearMap.BilinForm.congr (LinearEquiv.ofTop (⊤ : Submodule R M) (by simp)).symm B :=
        LinearMap.ext₂ fun x y ↦ by
          rw [congr_apply, LinearEquiv.symm_symm, LinearEquiv.ofTop_apply,
            LinearEquiv.ofTop_apply, restrict_apply, domRestrict_apply]
      rw [he, isModular_congr_iff]
      exact h
    · have : Subsingleton (if j = i then ⊤ else ⊥ : Submodule R M) := by
        rw [ite_eq_right hj]
        infer_instance
      exact isModular_of_subsingleton

/-- A `π ^ i`-modular form, split as a single constituent
(`LinearMap.BilinForm.IsModular.isJordanSplitting`), has all its rank at scale `π ^ i`. -/
@[simp]
theorem IsModular.ranks_isJordanSplitting [Nontrivial R] [Module.Finite R M] {π : R} {i : ℕ}
    (h : B.IsModular (π ^ i)) : h.isJordanSplitting.ranks = Finsupp.single i (finrank R M) := by
  ext j
  rw [IsJordanSplitting.ranks_apply]
  by_cases hj : j = i
  · rw [ite_eq_left hj, finrank_top, hj, Finsupp.single_eq_same]
  · rw [ite_eq_right hj, finrank_bot, Finsupp.single_apply, ite_eq_right hj]

/-- **Reversing a Jordan splitting.** Let `N` be an internal direct sum decomposition of `M` with
`N i = ⊥` for `i > m`, and let `D` be a form for which the `N i` are orthogonal and `N (m - k)` is
`π ^ k`-modular for `k ≤ m`. Then `k ↦ N (m - k)`, extended by `⊥`, is a Jordan splitting of `D`. -/
theorem isJordanSplitting_reverse {N : ℕ → Submodule R M} {π : R} (hN : DirectSum.IsInternal N)
    {D : BilinForm R M} {m : ℕ} (htop : ∀ i, m < i → N i = ⊥)
    (horth : ∀ i k, i ≠ k → ∀ x ∈ N i, ∀ y ∈ N k, D x y = 0)
    (hmod : ∀ k ≤ m, (D.restrict (N (m - k))).IsModular (π ^ k)) :
    D.IsJordanSplitting π (fun k ↦ if k ≤ m then N (m - k) else ⊥) := by
  -- Reversing the indices up to `m` is an involution of `ℕ`.
  let τ (k : ℕ) : ℕ := if k ≤ m then m - k else k
  have hτ : Function.Involutive τ := fun k ↦ by
    simp only [τ]
    split_ifs <;> omega
  have hτN : (fun k ↦ if k ≤ m then N (m - k) else ⊥) = N ∘ τ := by
    funext k
    simp only [Function.comp_apply, τ]
    split_ifs with hk
    · rfl
    · exact (htop k (by omega)).symm
  refine hτN ▸ ⟨?_, fun k k' hkk' ↦ horth _ _ (hτ.injective.ne hkk'), fun k ↦ ?_⟩
  · exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).mpr
      ⟨hN.submodule_iSupIndep.comp hτ.injective,
        (hτ.surjective.iSup_comp N).trans hN.submodule_iSup_eq_top⟩
  · by_cases hk : k ≤ m
    · -- `τ k = m - k`; `simp` cannot rewrite inside the type of `restrict`, so rewrite with `rw`.
      have hτk : τ k = m - k := ite_eq_left hk
      rw [Function.comp_apply, hτk]
      exact hmod k hk
    · -- `τ k = k` and `N k = ⊥` is a subsingleton.
      have hτk : τ k = k := ite_eq_right hk
      rw [Function.comp_apply, hτk, htop k (by omega)]
      exact isModular_of_subsingleton

end Modular

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M}

variable [IsDomain R] [IsDiscreteValuationRing R]

/-- **Jordan splittings exist.** Over a discrete valuation ring with uniformizer `π`, every
nondegenerate symmetric bilinear form on a finite free module is an orthogonal direct sum of
submodules `N i` on which the form is `π ^ i`-modular. -/
private theorem exists_isJordanSplitting_of_free [Free R M] [Module.Finite R M] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {π : R} (hπ : Irreducible π) :
    ∃ N : ℕ → Submodule R M, B.IsJordanSplitting π N := by
  have hπ0 : ∀ i, π ^ i ∈ nonZeroDivisors R := fun i ↦
    mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hπ.ne_zero)
  suffices h : ∃ N : ℕ → Submodule R M, iSup N = ⊤ ∧
      (∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0) ∧
      ∀ i, (B.restrict (N i)).IsModular (π ^ i) by
    obtain ⟨N, htop, horth, hmod⟩ := h
    refine ⟨N, (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top N).mpr
      ⟨B.iSupIndep_of_restrict_separatingRight horth fun i ↦ ((hmod i).nondegenerate (hπ0 i)).2,
        htop⟩, horth, hmod⟩
  induction hn : finrank R M using Nat.strong_induction_on generalizing M with
  | _ n ih =>
  rcases subsingleton_or_nontrivial M with hM | hM
  · refine ⟨fun _ ↦ ⊥, Subsingleton.elim _ _, fun _ _ _ x hx _ _ ↦ ?_,
      fun _ ↦ isModular_of_subsingleton⟩
    rw [(Submodule.mem_bot R).mp hx, map_zero, LinearMap.zero_apply]
  -- Split off a modular summand `S` of scale `π ^ k`; its orthogonal complement `N'` is
  -- finite free of smaller rank, with a nondegenerate form.
  obtain ⟨S, k, hS0, hSc, hSk⟩ :=
    hB.exists_ne_bot_isModular_pow_isCompl_orthogonal hnd.ne_zero hπ
  obtain ⟨N'', htop', horth', hmod'⟩ := ih _ (hn ▸ S.finrank_lt_of_isCompl_of_ne_bot hSc hS0)
    (hB.restrict _)
    (B.nondegenerate_restrict_orthogonal_of_sup_eq_top hB.isRefl hnd.2 hSc.sup_eq_top) rfl
  -- Put `S` into the constituent of index `k` of the splitting of `N'`.
  let N : ℕ → Submodule R M := fun i ↦ (N'' i).map (B.orthogonal S).subtype
  have hNle : ∀ i, N i ≤ B.orthogonal S := fun i ↦ by simp [N, Submodule.map_subtype_le]
  have horthN : ∀ i j, i ≠ j → ∀ x ∈ N i, ∀ y ∈ N j, B x y = 0 := by
    rintro i j hij _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact horth' i j hij x hx y hy
  refine ⟨Function.update N k (S ⊔ N k), ?_, B.apply_eq_zero_update_sup hB.isRefl hNle horthN k,
    fun i ↦ ?_⟩
  · have : B.orthogonal S = ⨆ i, N i := by
      rw [← Submodule.map_iSup, htop', Submodule.map_top, Submodule.range_subtype]
    refine eq_top_iff.mpr (hSc.sup_eq_top ▸ sup_le (le_iSup_of_le k (by simp)) ?_)
    exact this.trans_le (iSup_mono fun i ↦ by
      rcases eq_or_ne i k with rfl | hik <;> simp [Function.update_of_ne, *])
  · have hNi : (B.restrict (N i)).IsModular (π ^ i) :=
      isModular_restrict_map_subtype_iff.mpr (hmod' i)
    rcases eq_or_ne i k with rfl | hik
    · rw [Function.update_self]
      exact hSk.restrict_sup hB (hπ0 i) hNi fun x hx y hy ↦ mem_orthogonal_iff.mp (hNle i hy) x hx
    · rwa [Function.update_of_ne hik]

/-- **Jordan splittings exist.** Over a discrete valuation ring with uniformizer `π`, every
nondegenerate symmetric bilinear form on a finite module is an orthogonal direct sum of submodules
`N i` on which the form is `π ^ i`-modular. Nondegeneracy forces the module to be torsion-free. -/
theorem IsSymm.exists_isJordanSplitting [Module.Finite R M] (hB : B.IsSymm)
    (hnd : B.Nondegenerate) {π : R} (hπ : Irreducible π) :
    ∃ N : ℕ → Submodule R M, B.IsJordanSplitting π N := by
  have := hnd.1.isTorsionFree
  exact exists_isJordanSplitting_of_free hB hnd hπ

section Uniqueness

/-! ### Uniqueness of the ranks of the constituents -/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M} {π : R}
  {N : ℕ → Submodule R M}

/-- A vector of the `π ^ m`-modular constituent `N m` of a Jordan splitting which pairs into
`π ^ (m + e) R` with the whole constituent is `π ^ e` times a vector of it. -/
theorem IsJordanSplitting.exists_eq_smul_of_forall_dvd
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) {m e : ℕ} {u : M} (hu : u ∈ N m)
    (hdvd : ∀ z ∈ N m, π ^ (m + e) ∣ B u z) : ∃ w : N m, u = π ^ e • (w : M) := by
  obtain ⟨w, hw⟩ := (h.isModular m).exists_eq_smul_of_forall_dvd (pow_mem hπ m)
    (pow_mem hπ e) (x := ⟨u, hu⟩) fun z ↦ by
      rw [← pow_add, restrict_apply, domRestrict_apply]
      exact hdvd z z.property
  exact ⟨w, by simpa using congrArg Subtype.val hw⟩

open scoped Pointwise

/-- A vector pairing into `π ^ j R` has its component of index `i` divisible by
`π ^ (j - i)` in that constituent. -/
theorem IsJordanSplitting.mem_iSup_smul_of_forall_dvd (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) {j : ℕ} {x : M} (hx : ∀ y, π ^ j ∣ B x y) :
    x ∈ ⨆ i, π ^ (j - i) • N i := by
  classical
  obtain ⟨f, rfl⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' N x).mp
    (h.isInternal.submodule_iSup_eq_top ▸ Submodule.mem_top)
  refine Submodule.dfinsuppSum_mem _ _ _ fun i _ ↦ le_iSup (fun k ↦ π ^ (j - k) • N k) i ?_
  by_cases hi : j ≤ i
  · simp [Nat.sub_eq_zero_of_le hi]
  obtain ⟨z, hz⟩ := h.exists_eq_smul_of_forall_dvd hπ (f i).property (e := j - i) fun y hy ↦ by
    rw [Nat.add_sub_cancel' (by omega : i ≤ j)]
    have hy' := hx (⟨y, hy⟩ : N i)
    rwa [h.apply_dfinsuppSum] at hy'
  rw [hz]
  exact Submodule.smul_mem_pointwise_smul _ _ _ z.property

/-- **A vector pairing into `π ^ j R` lies in the constituents of index at least `j`, modulo `π`.**
If `π` is a non-zero-divisor and every value `B x y` is divisible by `π ^ j`, then `x` is the sum
of a vector of the constituents of index at least `j` of a Jordan splitting and a vector of `π M`.
-/
theorem IsJordanSplitting.mem_biSup_sup_smul_top (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) {j : ℕ} {x : M} (hx : ∀ y, π ^ j ∣ B x y) :
    x ∈ (⨆ i ∈ Set.Ici j, N i) ⊔ Ideal.span {π} • ⊤ := by
  suffices (⨆ i, π ^ (j - i) • N i) ≤ (⨆ i ∈ Set.Ici j, N i) ⊔ Ideal.span {π} • ⊤ from
    this (h.mem_iSup_smul_of_forall_dvd hπ hx)
  refine iSup_le fun i ↦ ?_
  by_cases hi : j ≤ i
  · rw [Nat.sub_eq_zero_of_le hi, pow_zero, one_smul]
    exact le_sup_of_le_left (le_iSup₂ (f := fun i (_ : i ∈ Set.Ici j) ↦ N i) i hi)
  refine le_sup_of_le_right ?_
  intro z hz
  obtain ⟨w, _, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists ..).mp hz
  exact Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr (dvd_pow_self π (by omega)))
    Submodule.mem_top

/-- The constituents of index at least `j` of a Jordan splitting have rank at most that of the
constituents of index at least `j` of any other Jordan splitting. By Nakayama's lemma, the second
family and the constituents of index below `j` of the first one span the module, since they
already span it modulo `π`. -/
private theorem IsJordanSplitting.rank_biSup_le [IsDomain R] [IsLocalRing R] [Module.Finite R M]
    {N' : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) (h' : B.IsJordanSplitting π N')
    (hπ : π ≠ 0) (hπ' : ¬IsUnit π) (j : ℕ) :
    Module.rank R ↥(⨆ i ∈ Set.Ici j, N i) ≤ Module.rank R ↥(⨆ i ∈ Set.Ici j, N' i) := by
  set A := ⨆ i ∈ Set.Ici j, N i
  set A' := ⨆ i ∈ Set.Ici j, N' i
  set C := ⨆ i ∈ Set.Iio j, N i
  have hAC : A ⊔ C = ⊤ := by
    rw [← iSup_union, Set.Ici_union_Iio, iSup_univ, h.isInternal.submodule_iSup_eq_top]
  have hAC' : A ⊓ C = ⊥ := (h.isInternal.submodule_iSupIndep.disjoint_biSup_biSup
    (Set.disjoint_left.mpr fun i hi hi' ↦ (Set.mem_Iio.mp hi').not_ge hi)).eq_bot
  have hle : A ≤ A' ⊔ Ideal.span {π} • ⊤ := fun x hx ↦
    h'.mem_biSup_sup_smul_top (mem_nonZeroDivisors_of_ne_zero hπ)
      (h.pow_dvd_apply_of_mem_biSup hx)
  have htop : A' ⊔ C = ⊤ := by
    refine top_le_iff.mp (Submodule.le_of_le_smul_of_le_jacobson
      (I := Ideal.span {π}) Module.Finite.fg_top ?_ ?_)
    · rw [IsLocalRing.ringJacobson_eq_maximalIdeal, Ideal.span_singleton_le_iff_mem]
      exact (IsLocalRing.mem_maximalIdeal π).mpr hπ'
    · exact hAC.ge.trans
        (sup_le (hle.trans (sup_le_sup_right le_sup_left _)) (le_sup_right.trans le_sup_left))
  have hrank := Submodule.rank_sup_add_rank_inf_eq A C
  have hrank' := Submodule.rank_add_le_rank_add_rank A' C
  rw [hAC, hAC', rank_bot, add_zero] at hrank
  rw [htop, hrank] at hrank'
  exact (Cardinal.add_le_add_iff_of_lt_aleph0
    ((Submodule.rank_le C).trans_lt (rank_lt_aleph0 R M))).mp hrank'

/-- In a Jordan splitting, the constituents of index at least `j` are the `j`-th constituent and
those of index at least `j + 1`. -/
private theorem IsJordanSplitting.rank_biSup_Ici [IsDomain R] (h : B.IsJordanSplitting π N)
    (j : ℕ) : Module.rank R ↥(⨆ i ∈ Set.Ici j, N i) =
      Module.rank R (N j) + Module.rank R ↥(⨆ i ∈ Set.Ici (j + 1), N i) := by
  have hdisj : N j ⊓ ⨆ i ∈ Set.Ici (j + 1), N i = ⊥ :=
    (h.isInternal.submodule_iSupIndep.disjoint_biSup (by simp)).eq_bot
  have hIci : Set.Ici j = insert j (Set.Ici (j + 1)) := by
    ext i
    simp only [Set.mem_Ici, Set.mem_insert_iff]
    omega
  rw [hIci, iSup_insert, ← Submodule.rank_sup_add_rank_inf_eq, hdisj, rank_bot, add_zero]

/-- **The ranks of the constituents of a Jordan splitting are invariants of the form.** Over a
local domain, any two Jordan splittings of a bilinear form on a finite module with respect to the
same nonzero non-unit `π` have constituents of equal rank at every index. -/
theorem IsJordanSplitting.finrank_eq [IsDomain R] [IsLocalRing R] [Module.Finite R M]
    {N' : ℕ → Submodule R M} (h : B.IsJordanSplitting π N) (h' : B.IsJordanSplitting π N')
    (hπ : π ≠ 0) (hπ' : ¬IsUnit π) (j : ℕ) : finrank R (N j) = finrank R (N' j) := by
  have hA : ∀ j,
      Module.rank R ↥(⨆ i ∈ Set.Ici j, N i) = Module.rank R ↥(⨆ i ∈ Set.Ici j, N' i) :=
    fun j ↦ (h.rank_biSup_le h' hπ hπ' j).antisymm (h'.rank_biSup_le h hπ hπ' j)
  have hj := hA j
  rw [h.rank_biSup_Ici, h'.rank_biSup_Ici, ← hA (j + 1),
    Cardinal.add_right_inj_of_lt_aleph0 ((Submodule.rank_le _).trans_lt (rank_lt_aleph0 R M))]
    at hj
  rw [finrank, finrank, hj]

/-- **The ranks of the Jordan constituents are isometry invariants.** Over a local domain, if a
bilinear form is isometric to a bilinear form on a finite module, then Jordan splittings of the
two forms with respect to the same nonzero non-unit `π` have constituents of equal rank at every
index. -/
theorem IsJordanSplitting.finrank_eq_of_equivalent [IsDomain R] [IsLocalRing R] {M' : Type*}
    [AddCommGroup M'] [Module R M'] [Module.Finite R M'] {B' : BilinForm R M'}
    {N' : ℕ → Submodule R M'} (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N')
    (hB : B.Equivalent B') (hπ : π ≠ 0) (hπ' : ¬IsUnit π) (j : ℕ) :
    finrank R (N j) = finrank R (N' j) := by
  obtain ⟨e⟩ := hB
  rw [← (e.toLinearEquiv).finrank_map_eq (N j)]
  exact (h.map_isometryEquiv e).finrank_eq h' hπ hπ' j

end Uniqueness

section Constituents

/-! ### The constituents as modules, and their residue forms -/

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : BilinForm R M} {π : R}
  {N : ℕ → Submodule R M}

/-- Each constituent of a Jordan splitting is complementary to the sum of the others. -/
theorem IsJordanSplitting.isCompl_biSup_ne (h : B.IsJordanSplitting π N) (j : ℕ) :
    IsCompl (N j) (⨆ (i) (_ : i ≠ j), N i) :=
  h.isInternal.submodule_iSupIndep.isCompl_biSup_ne h.isInternal.submodule_iSup_eq_top j

/-- The constituents of a Jordan splitting of a finite module are finite. -/
theorem IsJordanSplitting.finite [Module.Finite R M] (h : B.IsJordanSplitting π N) (j : ℕ) :
    Module.Finite R (N j) :=
  .of_surjective _ (Submodule.projectionOnto_surjective (h.isCompl_biSup_ne j))

/-- The constituents of a Jordan splitting of a finite flat module over a local ring are free,
being finite flat direct summands. -/
theorem IsJordanSplitting.free [IsLocalRing R] [Module.Flat R M] [Module.Finite R M]
    (h : B.IsJordanSplitting π N) (j : ℕ) : Module.Free R (N j) :=
  ((N j).finite_free_of_isCompl (h.isCompl_biSup_ne j)).2

/-- The rank of the sum of the constituents of index at most `j` of a Jordan splitting of a
finite flat module over a local ring is the sum of their ranks. -/
theorem IsJordanSplitting.finrank_biSup_Iic [IsLocalRing R] [Module.Flat R M] [Module.Finite R M]
    (h : B.IsJordanSplitting π N) (j : ℕ) :
    finrank R ↥(⨆ i ∈ Set.Iic j, N i) = ∑ i ∈ Finset.Iic j, finrank R (N i) := by
  have := h.free
  have := h.finite
  rw [iSup_subtype', Finset.sum_subtype (Finset.Iic j) (p := (· ∈ Set.Iic j)) (by simp)]
  exact TauCeti.finrank_iSup_eq_sum_finrank_of_iSupIndep (V := fun i : Set.Iic j ↦ N i)
    (h.isInternal.submodule_iSupIndep.comp Subtype.val_injective)

/-- A free constituent of a Jordan splitting of a finite module has nonzero rank exactly when it
is nonzero. -/
theorem IsJordanSplitting.mem_support_ranks_iff [Nontrivial R] [Module.Finite R M]
    (h : B.IsJordanSplitting π N) {i : ℕ} [Module.Free R (N i)] :
    i ∈ h.ranks.support ↔ N i ≠ ⊥ := by
  have := h.finite i
  rw [Finsupp.mem_support_iff, ranks_apply, ne_eq, finrank_eq_zero_iff_of_free,
    Submodule.subsingleton_iff_eq_bot]

/-- **The ranks of a Jordan splitting add up to the rank of the module**, for a finite flat module
over a local ring. -/
theorem IsJordanSplitting.degree_ranks_eq_finrank [IsLocalRing R] [Module.Flat R M]
    [Module.Finite R M] (h : B.IsJordanSplitting π N) : h.ranks.degree = finrank R M := by
  classical
  have := h.free; have := h.finite
  rw [← TauCeti.finsum_finrank_eq_finrank_of_isInternal h.isInternal h.hasFiniteSupport,
    finsum_eq_sum_of_support_subset _ (s := h.ranks.support) fun i hi ↦ by simpa using hi,
    Finsupp.degree_apply]
  simp only [ranks_apply]

/-- **A modular form has only one Jordan splitting.** Over a local domain, every Jordan splitting
of a `π ^ i`-modular form on a finite flat module, with respect to a nonzero non-unit `π`, is the
single constituent `LinearMap.BilinForm.IsModular.isJordanSplitting`: its constituent of index `i`
is the whole module and the others are zero. -/
theorem IsModular.eq_ite_of_isJordanSplitting [IsDomain R] [IsLocalRing R] [Module.Flat R M]
    [Module.Finite R M] {i : ℕ} (hmod : B.IsModular (π ^ i)) (h : B.IsJordanSplitting π N)
    (hπ : π ≠ 0) (hπ' : ¬IsUnit π) : N = fun j ↦ if j = i then ⊤ else ⊥ := by
  have hbot (j : ℕ) (hj : j ≠ i) : N j = ⊥ := by
    have := h.free j; have := h.finite j
    have : Subsingleton (N j) := (Module.finrank_eq_zero_iff_of_free R (N j)).mp <| by
      rw [h.finrank_eq hmod.isJordanSplitting hπ hπ' j, ite_eq_right hj, finrank_bot]
    exact Submodule.eq_bot_of_subsingleton
  funext j
  split_ifs with hj
  · subst hj
    refine eq_top_iff.mpr (h.isInternal.submodule_iSup_eq_top ▸ iSup_le fun k ↦ ?_)
    rcases eq_or_ne k j with rfl | hk
    · exact le_rfl
    · exact (hbot k hk).symm ▸ bot_le
  · exact hbot j hj

/-- The constituent `N k` of a Jordan splitting is orthogonal, on both sides, to the constituents of
index in any set `s` not containing `k`. -/
private theorem IsJordanSplitting.apply_eq_zero_of_mem_of_mem_biSup
    (h : B.IsJordanSplitting π N) {k : ℕ} {s : Set ℕ} (hk : k ∉ s) {u v : M} (hu : u ∈ N k)
    (hv : v ∈ ⨆ i ∈ s, N i) : B u v = 0 ∧ B v u = 0 := by
  have hdisj : Disjoint ({k} : Set ℕ) s := Set.disjoint_singleton_left.mpr hk
  exact ⟨B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj (by simpa using hu) hv,
    B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj.symm hv (by simpa using hu)⟩

/-- Vectors of the constituents of index below `m` of a Jordan splitting which pair into `π ^ j R`
with these constituents pair with each other into `π ^ (2 * j + 1 - m) R`: for `m ≤ j` since their
components of index `i` are divisible by `π ^ (j - i)`, and for `j < m` directly. For `m = j` this
is `π ^ (j + 1) R`. -/
private theorem IsJordanSplitting.pow_dvd_apply_of_mem_biSup_Iio
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) {j m : ℕ} {x y : M}
    (hx : x ∈ ⨆ i ∈ Set.Iio m, N i) (hy : y ∈ ⨆ i ∈ Set.Iio m, N i)
    (hxz : ∀ z ∈ ⨆ i ∈ Set.Iio m, N i, π ^ j ∣ B x z)
    (hyz : ∀ z ∈ ⨆ i ∈ Set.Iio m, N i, π ^ j ∣ B y z) : π ^ (2 * j + 1 - m) ∣ B x y := by
  -- For `j < m` the exponent is at most `j`, and `hxz` at `y` is the claim.
  rcases lt_or_ge j m with hjm | hm
  · exact (pow_dvd_pow π (by omega)).trans (hxz y hy)
  induction m generalizing x y with
  | zero =>
    obtain rfl : x = 0 := by simpa using hx
    simp
  | succ m ih =>
    rw [show Set.Iio (m + 1) = insert m (Set.Iio m) from Order.Iio_succ_eq_insert m,
      iSup_insert] at hx hy hxz hyz
    obtain ⟨a, ha, x, hx', rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, hb, y, hy', rfl⟩ := Submodule.mem_sup.mp hy
    have h₁ {u v : M} (hu : u ∈ N m) (hv : v ∈ ⨆ i ∈ Set.Iio m, N i) : B u v = 0 :=
      (h.apply_eq_zero_of_mem_of_mem_biSup (by simp) hu hv).1
    have h₂ {u v : M} (hv : v ∈ ⨆ i ∈ Set.Iio m, N i) (hu : u ∈ N m) : B v u = 0 :=
      (h.apply_eq_zero_of_mem_of_mem_biSup (by simp) hu hv).2
    simp only [map_add, LinearMap.add_apply, h₁ ha hy', h₂ hx' hb, add_zero, zero_add]
    refine dvd_add ?_ ((pow_dvd_pow π (by omega)).trans
      (ih hx' hy' (fun z hz ↦ ?_) (fun z hz ↦ ?_) (by omega)))
    · -- The components in the `π ^ m`-modular constituent `N m` are divisible by `π ^ (j - m)`.
      have hdiv {u v : M} (hu : u ∈ N m) (hv : v ∈ ⨆ i ∈ Set.Iio m, N i)
          (huz : ∀ z ∈ N m ⊔ ⨆ i ∈ Set.Iio m, N i, π ^ j ∣ B (u + v) z) :
          ∃ w : N m, u = π ^ (j - m) • (w : M) :=
        h.exists_eq_smul_of_forall_dvd hπ hu fun z hz ↦ by
          rw [Nat.add_sub_cancel' (show m ≤ j by omega)]
          simpa [h₂ hv hz] using huz z (Submodule.mem_sup_left hz)
      obtain ⟨u, rfl⟩ := hdiv ha hx' hxz
      obtain ⟨v, rfl⟩ := hdiv hb hy' hyz
      rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← pow_add]
      calc π ^ (2 * j + 1 - (m + 1)) ∣ π ^ (j - m + (j - m)) * π ^ m := by
            rw [← pow_add]
            exact pow_dvd_pow π (by omega)
        _ ∣ π ^ (j - m + (j - m)) * B u v := mul_dvd_mul_left _ (h.pow_dvd_apply u.property v)
    · simpa [h₁ ha hz] using hxz z (Submodule.mem_sup_right hz)
    · simpa [h₁ hb hz] using hyz z (Submodule.mem_sup_right hz)

/-- Vectors of the constituents of index below `j` of a Jordan splitting which pair into `π ^ j R`
with these constituents have self-pairings in `π ^ (j + 2) R`, provided the constituent of index
`j - 1` is even at its own scale. -/
private theorem IsJordanSplitting.pow_add_two_dvd_apply_self_of_mem_biSup_Iio
    (h : B.IsJordanSplitting π N) (hπ : π ∈ nonZeroDivisors R) {j : ℕ}
    (hprev : ∀ w ∈ N (j - 1), π ^ j ∣ B w w) {x : M} (hx : x ∈ ⨆ i ∈ Set.Iio j, N i)
    (hxz : ∀ z ∈ ⨆ i ∈ Set.Iio j, N i, π ^ j ∣ B x z) : π ^ (j + 2) ∣ B x x := by
  rcases j with _ | k
  · obtain rfl : x = 0 := by simpa using hx
    simp
  rw [show Set.Iio (k + 1) = insert k (Set.Iio k) from Order.Iio_succ_eq_insert k,
    iSup_insert] at hx hxz
  obtain ⟨a, ha, x, hx', rfl⟩ := Submodule.mem_sup.mp hx
  have h₁ {u v : M} (hu : u ∈ N k) (hv : v ∈ ⨆ i ∈ Set.Iio k, N i) : B u v = 0 :=
    (h.apply_eq_zero_of_mem_of_mem_biSup (by simp) hu hv).1
  have h₂ {u v : M} (hv : v ∈ ⨆ i ∈ Set.Iio k, N i) (hu : u ∈ N k) : B v u = 0 :=
    (h.apply_eq_zero_of_mem_of_mem_biSup (by simp) hu hv).2
  simp only [map_add, LinearMap.add_apply, h₁ ha hx', h₂ hx' ha, add_zero, zero_add]
  refine dvd_add ?_ ?_
  · -- The component in the `π ^ k`-modular constituent `N k` is `π` times a vector of `N k`,
    -- whose self-pairing is divisible by `π ^ (k + 1)` by assumption.
    obtain ⟨w, rfl⟩ := h.exists_eq_smul_of_forall_dvd hπ ha (e := 1) fun z hz ↦ by
      simpa [h₂ hx' hz] using hxz z (Submodule.mem_sup_left hz)
    rw [pow_one]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, ← mul_assoc, ← sq]
    rw [show k + 1 + 2 = 2 + (k + 1) by omega, pow_add]
    exact mul_dvd_mul_left _ (hprev w (by simp))
  · have hxz' (z : M) (hz : z ∈ ⨆ i ∈ Set.Iio k, N i) : π ^ (k + 1) ∣ B x z := by
      simpa [h₁ ha hz] using hxz z (Submodule.mem_sup_right hz)
    have := h.pow_dvd_apply_of_mem_biSup_Iio hπ (m := k) hx' hx' hxz' hxz'
    rwa [show 2 * (k + 1) + 1 - k = k + 1 + 2 by omega] at this

/-- Vectors of the constituents of index above `j` of a Jordan splitting have self-pairings in
`π ^ (j + 2) R`, provided the constituent of index `j + 1` is even at its own scale. -/
private theorem IsJordanSplitting.pow_add_two_dvd_apply_self_of_mem_biSup_Ici
    (h : B.IsJordanSplitting π N) {j : ℕ} (hnext : ∀ w ∈ N (j + 1), π ^ (j + 2) ∣ B w w) {x : M}
    (hx : x ∈ ⨆ i ∈ Set.Ici (j + 1), N i) : π ^ (j + 2) ∣ B x x := by
  have hset : Set.Ici (j + 1) = insert (j + 1) (Set.Ici (j + 2)) := by
    ext i
    simp only [Set.mem_Ici, Set.mem_insert_iff]
    omega
  rw [hset, iSup_insert] at hx
  obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨had, hda⟩ := h.apply_eq_zero_of_mem_of_mem_biSup (by simp) ha hd
  simp only [map_add, LinearMap.add_apply, had, hda, add_zero, zero_add]
  exact dvd_add (hnext a ha) (h.pow_dvd_apply_of_mem_biSup hd d)

/-- A vector of a Jordan splitting decomposes into its projection to the constituent `N j`, a
vector `a` of the constituents of index below `j`, and a vector `d` of those above `j`; if the
vector pairs into `π ^ j R`, then `a` pairs into `π ^ j R` with the constituents below `j`. -/
private theorem IsJordanSplitting.exists_eq_projectionOnto_add_add (h : B.IsJordanSplitting π N)
    (j : ℕ) {x : M} (hx : ∀ z, π ^ j ∣ B x z) :
    ∃ a ∈ ⨆ i ∈ Set.Iio j, N i, ∃ d ∈ ⨆ i ∈ Set.Ici (j + 1), N i,
      x = (N j).projectionOnto _ (h.isCompl_biSup_ne j) x + a + d ∧
        ∀ z ∈ ⨆ i ∈ Set.Iio j, N i, π ^ j ∣ B a z := by
  have hK : ⨆ (i) (_ : i ≠ j), N i = (⨆ i ∈ Set.Iio j, N i) ⊔ ⨆ i ∈ Set.Ici (j + 1), N i := by
    rw [← iSup_union]
    refine iSup_congr fun i ↦ iSup_congr_Prop ?_ fun _ ↦ rfl
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_Ici]
    omega
  obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.mp
    (hK.le (Submodule.sub_projection_mem (h.isCompl_biSup_ne j) x))
  have hxe : x = (N j).projectionOnto _ (h.isCompl_biSup_ne j) x + a + d := by
    rw [add_assoc, had, Submodule.coe_projectionOnto_apply, add_sub_cancel]
  refine ⟨a, ha, d, hd, hxe, fun z hz ↦ ?_⟩
  have hp : ((N j).projectionOnto _ (h.isCompl_biSup_ne j) x : M) ∈ ⨆ i ∈ ({j} : Set ℕ), N i := by
    simp
  have hdz : B d z = 0 := B.apply_eq_zero_of_mem_biSup h.apply_eq_zero
    (Set.Iio_disjoint_Ici (Nat.le_succ j)).symm hd hz
  have hpz : B _ z = 0 := B.apply_eq_zero_of_mem_biSup h.apply_eq_zero (by simp) hp hz
  have hxz := hx z
  rw [hxe] at hxz
  simpa only [map_add, LinearMap.add_apply, hpz, hdz, zero_add, add_zero] using hxz

/-- The difference between the pairing of two vectors of a Jordan splitting and the pairing of their
projections to a constituent `N j` is the sum of the pairings of their components of index below
`j` and the sum of those of index above `j`. -/
private theorem IsJordanSplitting.apply_sub_apply_projectionOnto (h : B.IsJordanSplitting π N)
    {j : ℕ} {x y a a' d d' : M} (ha : a ∈ ⨆ i ∈ Set.Iio j, N i)
    (ha' : a' ∈ ⨆ i ∈ Set.Iio j, N i) (hd : d ∈ ⨆ i ∈ Set.Ici (j + 1), N i)
    (hd' : d' ∈ ⨆ i ∈ Set.Ici (j + 1), N i)
    (hxe : x = (N j).projectionOnto _ (h.isCompl_biSup_ne j) x + a + d)
    (hye : y = (N j).projectionOnto _ (h.isCompl_biSup_ne j) y + a' + d') :
    B x y - B ((N j).projectionOnto _ (h.isCompl_biSup_ne j) x)
      ((N j).projectionOnto _ (h.isCompl_biSup_ne j) y) = B a a' + B d d' := by
  have orth {s t : Set ℕ} (hst : Disjoint s t) {u v : M} (hu : u ∈ ⨆ i ∈ s, N i)
      (hv : v ∈ ⨆ i ∈ t, N i) : B u v = 0 :=
    B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hst hu hv
  have h₀₁ : Disjoint ({j} : Set ℕ) (Set.Iio j) := by simp
  have h₀₂ : Disjoint ({j} : Set ℕ) (Set.Ici (j + 1)) := by simp
  have h₁₂ : Disjoint (Set.Iio j) (Set.Ici (j + 1)) := Set.Iio_disjoint_Ici (Nat.le_succ j)
  set p := ((N j).projectionOnto _ (h.isCompl_biSup_ne j) x : M)
  set p' := ((N j).projectionOnto _ (h.isCompl_biSup_ne j) y : M)
  have hp : p ∈ ⨆ i ∈ ({j} : Set ℕ), N i := by simp [p]
  have hp' : p' ∈ ⨆ i ∈ ({j} : Set ℕ), N i := by simp [p']
  rw [hxe, hye]
  simp only [map_add, LinearMap.add_apply, orth h₀₁ hp ha', orth h₀₂ hp hd', orth h₀₁.symm ha hp',
    orth h₁₂ ha hd', orth h₀₂.symm hd hp', orth h₁₂.symm hd ha']
  ring

/-- **The residue form of a Jordan constituent.** Let `N` be a Jordan splitting of `B` with respect
to a non-zero-divisor `π`. On the vectors `x` with `π ^ j ∣ B x z` for all `z`, the form `B` agrees
modulo `π ^ (j + 1)` with its value on the images under a linear retraction `f` of `M` onto the
constituent `N j`. Thus the form `π ^ (-j) B` modulo `π` on these vectors is pulled back from the
residue form of the unimodular rescaling of `N j`.

If moreover the neighbouring constituents `N (j - 1)` and `N (j + 1)` are even at their own scales
(the first condition is vacuous for `j = 0`), then the self-pairings `B x x` of these vectors agree
with those of their images under `f` modulo `π ^ (j + 2)`. At `π = 2` this says that for a
constituent of type II between two constituents of type II, the quadratic residue form
`x ↦ 2 ^ (-j - 1) B x x` modulo `2` is also pulled back from that constituent. In general the
self-pairings need not be divisible by `π ^ (j + 1)`; only their differences are controlled. -/
theorem IsJordanSplitting.exists_pow_succ_dvd_sub (h : B.IsJordanSplitting π N)
    (hπ : π ∈ nonZeroDivisors R) (j : ℕ) :
    ∃ f : M →ₗ[R] N j, (∀ x : N j, f x = x) ∧ (∀ x y : M, (∀ z, π ^ j ∣ B x z) →
      (∀ z, π ^ j ∣ B y z) → π ^ (j + 1) ∣ B x y - B (f x) (f y)) ∧
      ((∀ w ∈ N (j - 1), π ^ j ∣ B w w) → (∀ w ∈ N (j + 1), π ^ (j + 2) ∣ B w w) →
        ∀ x : M, (∀ z, π ^ j ∣ B x z) → π ^ (j + 2) ∣ B x x - B (f x) (f x)) := by
  refine ⟨(N j).projectionOnto _ (h.isCompl_biSup_ne j), Submodule.projectionOnto_apply_left _,
    fun x y hx hy ↦ ?_, fun hprev hnext x hx ↦ ?_⟩
  · obtain ⟨a, ha, d, hd, hxe, hax⟩ := h.exists_eq_projectionOnto_add_add j hx
    obtain ⟨a', ha', d', hd', hye, hay⟩ := h.exists_eq_projectionOnto_add_add j hy
    rw [h.apply_sub_apply_projectionOnto ha ha' hd hd' hxe hye]
    exact dvd_add ((pow_dvd_pow π (by omega)).trans
      (h.pow_dvd_apply_of_mem_biSup_Iio hπ ha ha' hax hay))
      (h.pow_dvd_apply_of_mem_biSup hd d')
  · -- On the diagonal, both `B a a` and `B d d` gain a factor `π` from the parity of the
    -- neighbouring constituents.
    obtain ⟨a, ha, d, hd, hxe, hax⟩ := h.exists_eq_projectionOnto_add_add j hx
    rw [h.apply_sub_apply_projectionOnto ha ha hd hd hxe hxe]
    exact dvd_add (h.pow_add_two_dvd_apply_self_of_mem_biSup_Iio hπ hprev ha hax)
      (h.pow_add_two_dvd_apply_self_of_mem_biSup_Ici hnext hd)

/-- **Comparing Jordan constituents through their unimodular rescalings.** Over a local domain, let
`B` be a symmetric form on a finite free module, isometric to a form `B'`, and let `N` and `N'` be
Jordan splittings of `B` and `B'` with respect to the same nonzero non-unit `π`. To show that the
constituents `N j` and `N' j` are isometric, it suffices to show that their unimodular rescalings
`C` and `C'` (with `π ^ j C = B` on `N j`) are isometric, knowing that they are symmetric with unit
Gram determinants in bases of the same size, and that a linear map `φ` (the projection to `N j`
along the other constituents, pulled back by the isometry) carries `C'` to `C` modulo `π`, and on
the diagonal modulo `π ^ 2` when the neighbouring constituents of `N j` are even at their own
scales. -/
theorem IsJordanSplitting.equivalent_restrict_of_forall_unimodular [IsDomain R] [IsLocalRing R]
    [Module.Free R M] [Module.Finite R M] {M' : Type*} [AddCommGroup M'] [Module R M']
    {B' : BilinForm R M'} {N' : ℕ → Submodule R M'} (h : B.IsJordanSplitting π N)
    (h' : B'.IsJordanSplitting π N') (hB : B.IsSymm) (hBB' : B.Equivalent B') (hπ : π ≠ 0)
    (hπ' : ¬IsUnit π) (j : ℕ)
    (H : ∀ (C : BilinForm R (N j)) (C' : BilinForm R (N' j)), C.IsSymm → C'.IsSymm →
      (∀ x y : N j, π ^ j * C x y = B x y) → ∀ {n : ℕ} (b : Basis (Fin n) R (N j))
      (b' : Basis (Fin n) R (N' j)), IsUnit (C.toMatrix b).det → IsUnit (C'.toMatrix b').det →
      ∀ φ : N' j →ₗ[R] N j, (∀ x y, π ∣ C' x y - C (φ x) (φ y)) →
      ((∀ w ∈ N (j - 1), π ^ j ∣ B w w) → (∀ w ∈ N (j + 1), π ^ (j + 2) ∣ B w w) →
        ∀ x, π ^ 2 ∣ C' x x - C (φ x) (φ x)) → C.Equivalent C') :
    (B.restrict (N j)).Equivalent (B'.restrict (N' j)) := by
  obtain ⟨e⟩ := _root_.id hBB'
  set ε := e.toLinearEquiv
  have hε (u v : M) : B' (ε u) (ε v) = B u v := e.map_app v u
  have hεs (u v : M') : B (ε.symm u) (ε.symm v) = B' u v := by
    rw [← hε, ε.apply_symm_apply, ε.apply_symm_apply]
  have : Module.Finite R M' := Module.Finite.equiv ε
  have : Module.Free R M' := Module.Free.of_equiv ε
  have := h.finite j
  have := h.free j
  have := h'.finite j
  have := h'.free j
  have hπnz : π ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero hπ
  have hπj : π ^ j ∈ nonZeroDivisors R := pow_mem hπnz j
  -- Write the constituents as `π ^ j` times the unimodular forms `C` and `C'`.
  obtain ⟨C, hC, hCp⟩ := isModular_def.mp (h.isModular j)
  obtain ⟨C', hC', hC'p⟩ := isModular_def.mp (h'.isModular j)
  have hCapp (x y : N j) : π ^ j * C x y = B x y := by
    simpa using LinearMap.congr_fun₂ hC x y
  have hC'app (x y : N' j) : π ^ j * C' x y = B' x y := by
    simpa using LinearMap.congr_fun₂ hC' x y
  have hB' : B'.IsSymm := ⟨fun x y ↦ by rw [← hεs, ← hεs, hB.eq]⟩
  have hπj' : IsSMulRegular R (π ^ j) := .of_ne_zero (pow_ne_zero j hπ)
  have hCs : C.IsSymm := hπj'.isSymm_smul_iff.mp (hC ▸ hB.restrict (N j))
  have hC's : C'.IsSymm := hπj'.isSymm_smul_iff.mp (hC' ▸ hB'.restrict (N' j))
  -- The projection to `N j` carries `C'` to `C` modulo `π`, and on the diagonal modulo `π ^ 2`.
  obtain ⟨f, -, hf, hf₂⟩ := h.exists_pow_succ_dvd_sub hπnz j
  have hdvd (x : N' j) (z : M) : π ^ j ∣ B (ε.symm x) z := by
    rw [← hε, ε.apply_symm_apply]
    exact h'.pow_dvd_apply x.property (ε z)
  have hsub {x y : N' j} {k : ℕ} (hc : π ^ (j + k) ∣
      B (ε.symm x) (ε.symm y) - B (f (ε.symm x)) (f (ε.symm y))) :
      π ^ k ∣ C' x y - C (f (ε.symm x)) (f (ε.symm y)) := by
    obtain ⟨c, hc⟩ := hc
    exact ⟨c, (mul_cancel_left_mem_nonZeroDivisors hπj).mp (by
      rw [mul_sub, hC'app, hCapp, ← mul_assoc, ← pow_add, ← hc, hεs])⟩
  let b := Module.finBasis R (N j)
  let b' := (Module.finBasis R (N' j)).reindex
    (finCongr (h.finrank_eq_of_equivalent h' hBB' hπ hπ' j).symm)
  obtain ⟨u⟩ := H C C' hCs hC's hCapp b b' (b.isUnit_det_of_isPerfPair b C hCp)
    (b'.isUnit_det_of_isPerfPair b' C' hC'p) (f ∘ₗ ε.symm.toLinearMap ∘ₗ (N' j).subtype)
    (fun x y ↦ by simpa using hsub (k := 1) (hf _ _ (hdvd x) (hdvd y)))
    fun hprev hnext x ↦ hsub (k := 2) (hf₂ hprev hnext _ (hdvd x))
  rw [← hC, ← hC']
  exact (equivalent_smul_iff (IsRegular.of_ne_zero (pow_ne_zero j hπ))).mpr ⟨u⟩

/-- The sums of the constituents of a Jordan splitting of index at most `j` and at least `j + 1`
are complementary. -/
theorem IsJordanSplitting.isCompl_biSup_Iic_biSup_Ici (h : B.IsJordanSplitting π N)
    (j : ℕ) : IsCompl (⨆ i ∈ Set.Iic j, N i) (⨆ i ∈ Set.Ici (j + 1), N i) := by
  rw [show Set.Ici (j + 1) = (Set.Iic j)ᶜ by ext; simp]
  exact h.isInternal.submodule_iSupIndep.isCompl_biSup_biSup_compl
    h.isInternal.submodule_iSup_eq_top _

/-- Projecting to the constituents of index at most `j`, along those of index above `j`, changes
the form by its values on the components above `j`. -/
private theorem IsJordanSplitting.sub_apply_projectionOnto (h : B.IsJordanSplitting π N) (j : ℕ)
    (x y : M) :
    x - (⨆ i ∈ Set.Iic j, N i).projectionOnto _ (h.isCompl_biSup_Iic_biSup_Ici j) x ∈
      ⨆ i ∈ Set.Ici (j + 1), N i ∧
    B x y - B ((⨆ i ∈ Set.Iic j, N i).projectionOnto _ (h.isCompl_biSup_Iic_biSup_Ici j) x)
      ((⨆ i ∈ Set.Iic j, N i).projectionOnto _ (h.isCompl_biSup_Iic_biSup_Ici j) y) =
      B (x - (⨆ i ∈ Set.Iic j, N i).projectionOnto _ (h.isCompl_biSup_Iic_biSup_Ici j) x)
        (y - (⨆ i ∈ Set.Iic j, N i).projectionOnto _ (h.isCompl_biSup_Iic_biSup_Ici j) y) := by
  set hc := h.isCompl_biSup_Iic_biSup_Ici j
  have hdisj : Disjoint (Set.Iic j) (Set.Ici (j + 1)) :=
    Set.disjoint_left.mpr fun i hi hi' ↦ by simp_all; omega
  set p := (⨆ i ∈ Set.Iic j, N i).projectionOnto _ hc
  have hq (x : M) : x - p x ∈ ⨆ i ∈ Set.Ici (j + 1), N i := by
    simpa [p, Submodule.coe_projectionOnto_apply] using Submodule.sub_projection_mem hc x
  refine ⟨hq x, ?_⟩
  have h₁ := B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj (p x).property (hq y)
  have h₂ := B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj.symm (hq x) (p y).property
  simp only [map_sub, LinearMap.sub_apply] at h₁ h₂ ⊢
  linear_combination h₁ + h₂

/-- Projecting to the sum of the constituents of index at most `j`, along those of index above `j`,
preserves the form modulo `π ^ (j + 1)`. -/
theorem IsJordanSplitting.pow_succ_dvd_sub_apply_projectionOnto (h : B.IsJordanSplitting π N)
    (j : ℕ) (x y : M) :
    π ^ (j + 1) ∣ B x y - B ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) x) ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) y) := by
  obtain ⟨hx, hsub⟩ := h.sub_apply_projectionOnto j x y
  exact hsub ▸ h.pow_dvd_apply_of_mem_biSup hx _

/-- When `2 ∣ π` and the constituent of index `j + 1` of a Jordan splitting is even at its own
scale, the self-pairings of the vectors of the constituents of index above `j` are divisible by
`2 * π ^ (j + 1)`: the constituent of index `j + 1` is even, and the pairings on the others are
divisible by `π ^ (j + 2)`. -/
theorem IsJordanSplitting.two_mul_pow_succ_dvd_apply_self_of_mem_biSup
    (h : B.IsJordanSplitting π N) (h2 : 2 ∣ π) {j : ℕ}
    (hnext : ∀ w ∈ N (j + 1), 2 * π ^ (j + 1) ∣ B w w) {x : M}
    (hx : x ∈ ⨆ i ∈ Set.Ici (j + 1), N i) : 2 * π ^ (j + 1) ∣ B x x := by
  have hset : Set.Ici (j + 1) = insert (j + 1) (Set.Ici (j + 2)) := by
    ext i
    simp only [Set.mem_Ici, Set.mem_insert_iff]
    omega
  rw [hset, iSup_insert] at hx
  obtain ⟨a, ha, d, hd, rfl⟩ := Submodule.mem_sup.mp hx
  have hdisj' : Disjoint ({j + 1} : Set ℕ) (Set.Ici (j + 2)) := by simp
  simp only [map_add, LinearMap.add_apply,
    B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj' (by simpa using ha) hd,
    B.apply_eq_zero_of_mem_biSup h.apply_eq_zero hdisj'.symm hd (by simpa using ha),
    add_zero, zero_add]
  refine dvd_add (hnext a ha) ((mul_dvd_mul_right h2 _).trans ?_)
  rw [← pow_succ']
  exact h.pow_dvd_apply_of_mem_biSup hd d

/-- Projecting to the sum of the constituents of index at most `j`, along those of index above `j`,
preserves the self-pairings modulo `2 * π ^ (j + 1)` when `2 ∣ π` and the constituent of index
`j + 1` is even at its own scale. -/
theorem IsJordanSplitting.two_mul_pow_succ_dvd_sub_apply_projectionOnto
    (h : B.IsJordanSplitting π N) (h2 : 2 ∣ π) {j : ℕ}
    (hnext : ∀ w ∈ N (j + 1), 2 * π ^ (j + 1) ∣ B w w) (x : M) :
    2 * π ^ (j + 1) ∣ B x x - B ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) x) ((⨆ i ∈ Set.Iic j, N i).projectionOnto _
      (h.isCompl_biSup_Iic_biSup_Ici j) x) := by
  obtain ⟨hx, hsub⟩ := h.sub_apply_projectionOnto j x x
  exact hsub ▸ h.two_mul_pow_succ_dvd_apply_self_of_mem_biSup h2 hnext hx

/-- Over a local domain, the sum of the constituents of index at most `j` of a Jordan splitting of
a symmetric form on a finite free module has a Gram matrix `G` and a symmetric matrix `H` with
`G * H = π ^ j • 1`. When `2 ∣ π` and the constituent of index `j` is even at its own scale, `H`
has even diagonal. -/
theorem IsJordanSplitting.exists_basis_restrict_biSup_Iic [IsDomain R] [IsLocalRing R]
    [Module.Free R M] [Module.Finite R M] (h : B.IsJordanSplitting π N) (hB : B.IsSymm)
    (hπ : π ≠ 0) (j : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (b : Basis ι R ↥(⨆ i ∈ Set.Iic j, N i))
      (H : Matrix ι ι R), (B.restrict (⨆ i ∈ Set.Iic j, N i)).toMatrix b * H = π ^ j • 1 ∧
      H.IsSymm ∧ (2 ∣ π → (∀ w ∈ N j, 2 * π ^ j ∣ B w w) → ∀ i, 2 ∣ H i i) := by
  classical
  set A := ⨆ i ∈ Set.Iic j, N i
  obtain ⟨_, _⟩ := A.finite_free_of_isCompl (h.isCompl_biSup_Iic_biSup_Ici j)
  have : Finite (Set.Iic j) := (Set.finite_Iic j).to_subtype
  -- `A` is the orthogonal internal sum of the constituents of index at most `j`.
  have hmap (i : Set.Iic j) : ((N i).comap A.subtype).map A.subtype = N i := by
    rw [Submodule.map_comap_subtype, inf_of_le_right (le_biSup N i.property)]
  obtain ⟨ι, _, _, b, H, hH, hHs, hHd⟩ := exists_basis_toMatrix_mul_eq_of_isInternal
    (hB.restrict A) hπ (DirectSum.isInternal_biSup_submodule_of_iSupIndep (Set.Iic j)
      (h.isInternal.submodule_iSupIndep.comp Subtype.val_injective))
    (fun i i' hii x hx y hy ↦ h.apply_eq_zero i i' (fun h ↦ hii (Subtype.ext h)) _ hx _ hy)
    (e := fun i ↦ i) (fun i ↦ isModular_restrict_map_subtype_iff.mp ((hmap i).symm ▸ h.isModular i))
    (fun i ↦ i.property)
  exact ⟨ι, _, _, b, H, hH, hHs, fun h2 heven ↦ hHd h2 fun i hi w hw ↦ heven _ (hi ▸ hw)⟩

end Constituents

/-- Equal constituent ranks transfer finite generation between Jordan splittings with finite free
constituents. -/
theorem IsJordanSplitting.finite_of_finrank_eq
    {R M M' : Type*} [CommRing R] [IsDomain R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M'] [Module R M']
    {B : BilinForm R M} {B' : BilinForm R M'} {π : R}
    {N : ℕ → Submodule R M} {N' : ℕ → Submodule R M'}
    [∀ i, Module.Free R (N' i)] [∀ i, Module.Finite R (N' i)]
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N')
    (hrank : ∀ i, finrank R (N i) = finrank R (N' i)) : Module.Finite R M' := by
  classical
  have hs : {i | N' i ≠ ⊥}.Finite := h.finite_support_finrank.subset fun i hi ↦ by
    rw [Function.mem_support, hrank i]
    exact fun hz ↦ hi (Submodule.subsingleton_iff_eq_bot.mp
      ((Module.finrank_eq_zero_iff_of_free R (N' i)).mp hz))
  have hfg := Submodule.fg_biSup hs.toFinset N' (fun i _ ↦ Module.Finite.iff_fg.mp inferInstance)
  have htop : (⨆ i ∈ hs.toFinset, N' i) = ⊤ := by
    rw [← h'.isInternal.submodule_iSup_eq_top]
    apply le_antisymm
    · exact iSup₂_le fun i _ ↦ le_iSup N' i
    · refine iSup_le fun i ↦ ?_
      by_cases hi : N' i = ⊥
      · simp [hi]
      · exact le_iSup_of_le i (le_iSup_of_le (hs.mem_toFinset.mpr hi) le_rfl)
  exact .of_fg_top (htop ▸ hfg)

/-- Prefixwise matching Jordan splittings of the same constituent ranks give isometric forms
once the first splitting has finite support. -/
theorem IsJordanSplitting.equivalent_of_forall_exists_equivalent_restrict
    {R M M' : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup M'] [Module R M'] [Module.Free R M'] [Module.Finite R M']
    {B : BilinForm R M} {B' : BilinForm R M'} {π : R}
    {N : ℕ → Submodule R M} {N' : ℕ → Submodule R M'}
    (h : B.IsJordanSplitting π N) (h' : B'.IsJordanSplitting π N')
    (hπ : π ≠ 0) (hπu : ¬IsUnit π)
    (hrank : ∀ i, finrank R (N i) = finrank R (N' i))
    (hprefix : ∀ k, ∃ N'' : ℕ → Submodule R M', B'.IsJordanSplitting π N'' ∧
      ∀ i < k, (B.restrict (N i)).Equivalent (B'.restrict (N'' i))) : B.Equivalent B' := by
  -- Beyond the nonzero constituents of `N`, both splittings vanish.
  obtain ⟨K, hK⟩ := h.hasFiniteSupport.bddAbove
  obtain ⟨N'', h'', hlow⟩ := hprefix (K + 1)
  refine equivalent_of_isInternal h.isInternal h''.isInternal h.apply_eq_zero h''.apply_eq_zero
    fun i ↦ ?_
  by_cases hi : i < K + 1
  · exact hlow i hi
  have hN : N i = ⊥ := by
    by_contra hne
    exact hi (Nat.lt_succ_of_le (hK hne))
  have hN'' : N'' i = ⊥ := by
    have := h''.finite i
    rw [← Submodule.finrank_eq_zero, ← h'.finrank_eq h'' hπ hπu i,
      ← hrank i, hN, finrank_bot]
  have := Submodule.subsingleton_iff_eq_bot.mpr hN
  have := Submodule.subsingleton_iff_eq_bot.mpr hN''
  exact ⟨⟨LinearEquiv.ofSubsingleton _ _, fun x y ↦ by
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    simp⟩⟩


end LinearMap.BilinForm
